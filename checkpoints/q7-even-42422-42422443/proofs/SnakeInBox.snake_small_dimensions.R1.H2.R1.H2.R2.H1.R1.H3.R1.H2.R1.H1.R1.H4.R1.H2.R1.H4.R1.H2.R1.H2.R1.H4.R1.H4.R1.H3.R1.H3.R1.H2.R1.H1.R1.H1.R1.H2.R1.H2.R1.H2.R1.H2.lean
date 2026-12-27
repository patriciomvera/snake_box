import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s20708 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 13690830878) (lf 155659) (lf 155659)) (node (lf 90673421238057828838834188) (lf 122055186087948) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 2007237) (lf 846767995585265702) (lf 2007237) (lf 2007237)) (lf 3326221)) (node (node (lf 9887797121270329483268) (lf 12214452278) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12148170899) (lf 792711605917188110) (lf 12148170899) (lf 12148170899)) (node (lf 8781695141208057757862) (lf 1153049061109858372) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244369)) (node (node (lf 1677910037) (lf 1135026961187274842) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648923) (lf 1153006177068728342) (lf 103916399648923) (lf 103916399648923)) (lf 16040927409) (lf 1089566)) (node (node (lf 125905692598437) (lf 846761398985261082) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 8560027928508030550048) (lf 4899528773) (lf 4899528773)) (lf 7986667575) (lf 13690830855))) (node (node (node (lf 7158066364012550996100) (lf 11543363628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 7674584201973245181964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1126020317460381850) (lf 1153035865627951152) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178785)) (node (node (lf 79174434898054) (lf 125356808634426) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002857885867424759972) (lf 882783598464761870) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 909387) (lf 3375461)) (node (node (lf 981886983751221386) (lf 1022425976460066828) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107373) (lf 1153022669743390742) (lf 12685107373) (lf 12685107373)) (lf 1153052362329948336) (lf 918828891043889196)) (node (node (lf 127005875298467) (lf 140752723378208) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504331) (lf 7674728328156437577760) (lf 14698504331) (lf 14698504331)) (lf 2089211) (lf 16912523388))) (node (node (node (lf 1630343) (lf 100067235512366) (lf 1630343) (lf 1630343)) (node (lf 131404458762415) (lf 999913475881435148) (lf 131404458762415) (lf 131404458762415)) (node (lf 827491) (lf 999913478834225208) (lf 827491) (lf 827491)) (lf 3408175)) (node (node (lf 11879456911) (lf 138552156323916) (lf 11879456911) (lf 11879456911)) (node (lf 101717107859607) (lf 140747554865172) (lf 101717107859607) (lf 101717107859607)) (lf 2056395) (lf 3482023)) (node (node (lf 17044242358287) (lf 1044959917650018318) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216607263) (lf 122055857766422) (lf 69823216607263) (lf 69823216607263)) (lf 2007219) (lf 1135002772669693998)) (node (node (lf 11342766245) (lf 1022425979412856888) (lf 11342766245) (lf 11342766245)) (node (lf 130305886822541) (lf 1153012775078117412) (lf 130305886822541) (lf 130305886822541)) (lf 1720444884832141374) (lf 119855827861582))) (node (node (node (lf 1138699) (lf 100067638165556) (lf 1138699) (lf 1138699)) (node (lf 97318524526737) (lf 6789095451536813932558) (lf 97318524526737) (lf 97318524526737)) (node (lf 128108474179749) (lf 140750105575484) (lf 128108474179749) (lf 128108474179749)) (lf 3391803)) (node (node (lf 14161207443) (lf 139652607492186) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 101161244229652) (lf 66524279119897) (lf 66524279119897)) (lf 15906676909) (lf 3416479)) (node (node (lf 11476967587) (lf 17181728788) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 8560117997202043240474) (lf 1613893) (lf 1613893)) (lf 7852564533) (lf 918834388602028086)) (node (node (lf 11611234467) (lf 1044959922079203408) (lf 11611234467) (lf 11611234467)) (node (lf 12396576851988690042896) (lf 936838888621211684) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293443) (lf 1035953267681312868)))) (node (node (node (node (lf 1335429) (lf 15301640222) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 7674521151578461880332) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794139) (lf 1153029267886997542) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 11611021453) (lf 138550679928886) (lf 11611021453) (lf 11611021453)) (node (lf 12550824099) (lf 7674674275065304383502) (lf 12550824099) (lf 12550824099)) (node (lf 66527500755045) (lf 140752388145222) (lf 66527500755045) (lf 66527500755045)) (lf 3424599)) (node (node (lf 3825410069) (lf 1144052852273938552) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 999887088273063958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 17248919785) (lf 9060401182)) (node (node (lf 8412490009117514285188) (lf 1044959918455324698) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1153018272367902752) (lf 7047028805) (lf 7047028805)) (lf 139654554501302) (lf 1106006))) (node (node (node (lf 565253) (lf 126455380754476) (lf 565253) (lf 565253)) (node (lf 26941189316623) (lf 1153018271025725452) (lf 26941189316623) (lf 26941189316623)) (node (lf 17047478490) (lf 7674692312553558081592) (lf 17047478490) (lf 17047478490)) (lf 3293473)) (node (node (lf 1140973581) (lf 139650460008506) (lf 1140973581) (lf 1140973581)) (node (lf 1098981675520925860) (lf 1153030365788028942) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 614443) (lf 3359079)) (node (node (lf 12684894349) (lf 675618016075104270) (lf 12684894349) (lf 12684894349)) (node (lf 16980091053) (lf 855766398747000854) (lf 16980091053) (lf 16980091053)) (lf 958563) (lf 1035922481355735084)) (node (node (lf 8486322021408760414342) (lf 1022425978070679588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 999907979665391648) (lf 42336231399437) (lf 42336231399437)) (lf 68726792364093) (lf 17046683655))) (node (node (node (lf 335889) (lf 119858445107246) (lf 335889) (lf 335889)) (node (lf 131404458745999) (lf 140752387670028) (lf 131404458745999) (lf 131404458745999)) (node (lf 1876195) (lf 140749837140024) (lf 1876195) (lf 1876195)) (lf 3211569)) (node (node (lf 14026940557) (lf 15435874382) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 828750296124751892) (lf 135802505322663) (lf 135802505322663)) (lf 8389501029) (lf 3539315)) (node (node (lf 10551816850933027127310) (lf 124804904730644) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 140200551833775) (lf 1153049058022850582) (lf 140200551833775) (lf 140200551833775)) (lf 2023603) (lf 12080021511)) (node (node (lf 11879653541) (lf 936852083230507068) (lf 11879653541) (lf 11879653541)) (node (lf 1062962225558880396) (lf 6936804524210208047140) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9445881521099734106334) (lf 9060679758))) (node (node (node (lf 9597722763) (lf 12080234548) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 6789122473134578204686) (lf 11879686313) (lf 11879686313)) (node (lf 9003074083391570215076) (lf 936853182272372798) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309885)) (node (node (lf 1243006692703223812) (lf 15436021862) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101717040857256) (lf 936853181466918932) (lf 101717040857256) (lf 101717040857256)) (lf 7449927759) (lf 3359103)) (node (node (lf 1351717) (lf 1022408384944848918) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 999903581216161818) (lf 13758931139) (lf 13758931139)) (lf 2007269) (lf 1035927978913873974)) (node (node (lf 12550791339) (lf 5534662810227242549260) (lf 12550791339) (lf 12550791339)) (node (lf 1712333) (lf 140748494962724) (lf 1712333) (lf 1712333)) (lf 3547567) (lf 1135032459483644004)))) (node (node (node (node (lf 1335431) (lf 17046683678) (lf 1335431) (lf 1335431)) (node (lf 103915728511117) (lf 6789095450437302304780) (lf 103915728511117) (lf 103915728511117)) (node (lf 12765696388745191309338) (lf 8560118009296671146032) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3277077)) (node (node (lf 1171471) (lf 1135007169977696310) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 1153022669206519822) (lf 33538930286613) (lf 33538930286613)) (node (lf 15638257833) (lf 1153049061915164752) (lf 15638257833) (lf 15638257833)) (lf 3440987)) (node (node (lf 50029859659787) (lf 1022399588180606988) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548349) (lf 738672808435154966) (lf 1548349) (lf 1548349)) (lf 15906513073) (lf 9060679710)) (node (node (lf 1368103) (lf 846764697520144416) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 999900283083882528) (lf 6107537483) (lf 6107537483)) (lf 13872496543863466164280) (lf 14630838362))) (node (node (node (lf 1105927) (lf 8043699245025388494892) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 1153022669072302092) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 17248805073) (lf 7674701319752812838968) (lf 17248805073) (lf 17248805073)) (lf 3309861)) (node (node (lf 2214731789) (lf 9371972912422530613306) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855654) (lf 1153035863346249742) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 2056429) (lf 3506535)) (node (node (lf 12617728140) (lf 1022407284896333838) (lf 12617728140) (lf 12617728140)) (node (lf 34638576148511) (lf 882787996511272982) (lf 34638576148511) (lf 34638576148511)) (lf 974899) (lf 11678048302)) (node (node (lf 3825541159) (lf 1022425978204897318) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 1153035864554209312) (lf 51132727140365) (lf 51132727140365)) (lf 14020088513050138345532) (lf 112159112216652))) (node (node (node (lf 598057) (lf 139649654702126) (lf 598057) (lf 598057)) (node (lf 8781505959783715651726) (lf 78071499751438) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1876069) (lf 999903583497863228) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 7674638256168252850316) (lf 14630469718) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076653869361651925158) (lf 122056528363540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389500973) (lf 3424633)) (node (node (lf 1297054836638023696) (lf 124806381305876) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 139650796044462) (lf 1153009475872096282) (lf 139650796044462) (lf 139650796044462)) (lf 1728691) (lf 98965106835508)) (node (node (lf 15637815465) (lf 122058407960636) (lf 15637815465) (lf 15637815465)) (node (lf 44535523106831) (lf 1153024869706203172) (lf 44535523106831) (lf 44535523106831)) (lf 9408965512754617893054) (lf 126452897726550))) (node (node (node (lf 10403045515) (lf 126455917625396) (lf 10403045515) (lf 10403045515)) (node (lf 3691421747) (lf 1153009475066789902) (lf 3691421747) (lf 3691421747)) (node (lf 108203214782563847118798918) (lf 140750239793214) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342661)) (node (node (lf 1237015) (lf 17046683768) (lf 1237015) (lf 1237015)) (node (lf 12416614568) (lf 114355383959572) (lf 12416614568) (lf 12416614568)) (lf 7449731119) (lf 3473791)) (node (node (lf 88253503491431971867082756) (lf 1022425977131155478) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 122056126201882) (lf 1630279) (lf 1630279)) (lf 8121147495) (lf 102263507501114)) (node (node (lf 1417261) (lf 7674485122781442850828) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 792724800056721446) (lf 6107619411) (lf 6107619411)) (lf 3227913) (lf 138547525812344)))) (node (node (node (node (lf 1597579) (lf 810742496161595436) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 1153009474932572172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122610245001371) (lf 855780692398161968) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 81605370651179753903570950) (lf 112162668904506) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93091568025198314593337380) (lf 855762000700489742) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 893027) (lf 3195229)) (node (node (lf 12550627467) (lf 1022408384273760268) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 1153018271696814102) (lf 68723570810925) (lf 68723570810925)) (lf 17248690353) (lf 810742499852582956)) (node (node (lf 88859811120682653817520134) (lf 1022431475360464928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 1153024869437767712) (lf 13758980291) (lf 13758980291)) (lf 1040507) (lf 15436128358))) (node (node (node (lf 581639) (lf 981879284820557868) (lf 581639) (lf 581639)) (node (lf 97318524510351) (lf 7305793435686459179020) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712289) (lf 1153025970560024632) (lf 1712289) (lf 1712289)) (lf 3309863)) (node (node (lf 5436088337) (lf 13690912844) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957911) (lf 140752387686414) (lf 101717107957911) (lf 101717107957911)) (lf 1958091) (lf 3457387)) (node (node (lf 34636831121435) (lf 855762001170251790) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705567) (lf 936831192039817238) (lf 69823216705567) (lf 69823216705567)) (lf 111830139851395718072385586) (lf 981880385338818606)) (node (node (lf 7046766629) (lf 1022431476434206768) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 140752387833888) (lf 114912724082885) (lf 114912724082885)) (lf 1139548161054703804) (lf 112159112495180))) (node (node (node (lf 1187973) (lf 95665565384750) (lf 1187973) (lf 1187973)) (node (lf 11215841098488869093392) (lf 7305586271203111387150) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 107598678076771388835266596) (lf 999907981544439868) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227961)) (node (node (lf 1812127763) (lf 17046683734) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 140748494503956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1941709) (lf 3187075)) (node (node (lf 158331889188880) (lf 124807857881108) (lf 158331889188880) (lf 158331889188880)) (node (lf 13624713411) (lf 7010591495007622332442) (lf 13624713411) (lf 13624713411)) (lf 8121131109) (lf 1135006071070359604)) (node (node (lf 3154485291) (lf 1022431477910601798) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 7674728330355460833316) (lf 1712209) (lf 1712209)) (lf 2105597) (lf 139647037456470))) (node (node (node (lf 13624369291) (lf 1035926877187457076) (lf 13624369291) (lf 13624369291)) (node (lf 3959840787) (lf 1153011674090078222) (lf 3959840787) (lf 3959840787)) (node (lf 131407143297191) (lf 8560181070686570725444) (lf 131407143297191) (lf 131407143297191)) (lf 3457359)) (node (node (lf 100065692762246) (lf 1144039658134208598) (lf 100065692762246) (lf 100065692762246)) (node (lf 94905178124558541550600218) (lf 17181687828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 17114718439) (lf 139647037456389)) (node (node (lf 99517413499043) (lf 140752723296278) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356253318) (lf 6125057710773940551712) (lf 13356253318) (lf 13356253318)) (lf 8523800663) (lf 1026922978548154426)) (node (node (lf 33538393350157) (lf 738667307118788620) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728659) (lf 7231952430489609371686) (lf 1728659) (lf 1728659)) (lf 3178765) (lf 11677319198))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 639006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307602444) (lf 6124994649384040972300) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16376283332) (lf 999902482509824038) (lf 16376283332) (lf 16376283332)) (lf 3162383)) (node (node (lf 9731940491) (lf 12214517814) (lf 9731940491) (lf 9731940491)) (node (lf 12550856883) (lf 1153018271159943182) (lf 12550856883) (lf 12550856883)) (node (lf 9076843046387410583718) (lf 936857580318883910) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260753)) (node (node (lf 2214797335) (lf 9372081016405773746266) (lf 2214797335) (lf 2214797335)) (node (lf 103916399583387) (lf 6789122477532624715798) (lf 103916399583387) (lf 103916399583387)) (lf 17248936145) (lf 1105950)) (node (node (lf 125906229469349) (lf 1022420479841370138) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416071) (lf 6789149504627947126816) (lf 5436416071) (lf 5436416071)) (lf 17114783975) (lf 13691314252))) (node (node (node (lf 106501) (lf 11543429164) (lf 106501) (lf 106501)) (node (lf 8707709976289488437388) (lf 738667310877016076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 68725718605901) (lf 140749300269104) (lf 68725718605901) (lf 68725718605901)) (lf 3211553)) (node (node (lf 95667176464518) (lf 126456320278586) (lf 95667176464518) (lf 95667176464518)) (node (lf 1098981675520925874) (lf 999906878945787918) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 909355) (lf 3391845)) (node (node (lf 10805797005) (lf 1022431474018287628) (lf 10805797005) (lf 10805797005)) (node (lf 16980091067) (lf 846759199492243478) (lf 16980091067) (lf 16980091067)) (lf 1153052362061512880) (lf 94567060324396)) (node (node (lf 127005875364007) (lf 1022418281489170468) (lf 127005875364007) (lf 127005875364007)) (node (lf 981896882577490058) (lf 882793494069411872) (lf 981896882577490058) (lf 981896882577490058)) (lf 2056411) (lf 16912539772))) (node (node (node (lf 204807) (lf 102266258800686) (lf 204807) (lf 204807)) (node (lf 131403519221903) (lf 1153035863212032012) (lf 131403519221903) (lf 131403519221903)) (node (lf 843875) (lf 1153035866164822072) (lf 843875) (lf 843875)) (lf 3457327)) (node (node (lf 14026940559) (lf 139651667968076) (lf 14026940559) (lf 14026940559)) (node (lf 135802102669463) (lf 936833390257324052) (lf 135802102669463) (lf 135802102669463)) (lf 2056363) (lf 3359091)) (node (node (lf 34636696870935) (lf 140752723230734) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911309487) (lf 140747555438614) (lf 105015911309487) (lf 105015911309487)) (lf 2056439) (lf 837768495663366196)) (node (node (lf 11879653543) (lf 1022431476971077688) (lf 11879653543) (lf 11879653543)) (node (lf 1062963875027697860) (lf 6789194542823244169252) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1720444884832075838) (lf 126452763508814))) (node (node (node (lf 1006739467) (lf 102266661453876) (lf 1006739467) (lf 1006739467)) (node (lf 11879702701) (lf 693632414114856974) (lf 11879702701) (lf 11879702701)) (node (lf 9003074085041039229124) (lf 140752388063292) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440955)) (node (node (lf 12013756563) (lf 15301804132) (lf 12013756563) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 140749836845076) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 16980484269) (lf 3441021)) (node (node (lf 12013838499) (lf 1022401787874983958) (lf 12013838499) (lf 12013838499)) (node (lf 11953832472922519257092) (lf 1153022670011826202) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16980549861) (lf 100064484245558)) (node (node (lf 12550774955) (lf 17181925598) (lf 12550774955) (lf 12550774955)) (node (lf 1513254010252525584) (lf 999913477492047908) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3326211) (lf 125353252028516)))) (node (node (node (node (lf 1597573) (lf 15435874334) (lf 1597573) (lf 1597573)) (node (lf 103915728511141) (lf 675616916093714444) (lf 103915728511141) (lf 103915728511141)) (node (lf 51133398278171) (lf 1153030367398641702) (lf 51133398278171) (lf 51133398278171)) (lf 3178773)) (node (node (lf 13758505101) (lf 139650191573046) (lf 13758505101) (lf 13758505101)) (node (lf 12550824083) (lf 828740402936217614) (lf 12550824083) (lf 12550824083)) (node (lf 66527500755017) (lf 1153049061244076102) (lf 66527500755017) (lf 66527500755017)) (lf 3490135)) (node (node (lf 3825475609) (lf 138001326563388) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150619963546) (lf 1153009475603660822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15906709681) (lf 119855827861534)) (node (node (lf 8412526037914533249156) (lf 1022408385615937568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 6936804522011184791584) (lf 7047094345) (lf 7047094345)) (lf 1693419988264583272) (lf 14630469637))) (node (node (node (lf 1155205) (lf 11543707692) (lf 1155205) (lf 1155205)) (node (lf 34637904994319) (lf 6936804511016068513804) (lf 34637904994319) (lf 34637904994319)) (node (lf 1827025) (lf 846777891189915704) (lf 1827025) (lf 1827025)) (lf 3326241)) (node (node (lf 2214731791) (lf 1135009369000886330) (lf 2214731791) (lf 2214731791)) (node (lf 1499191) (lf 936826793993306126) (lf 1499191) (lf 1499191)) (lf 109412288176133264657432618) (lf 3408231)) (node (node (lf 10738679948) (lf 1022399588314824718) (lf 10738679948) (lf 10738679948)) (node (lf 1135011022429913260) (lf 999903580947726358) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 958547) (lf 94566926450732)) (node (node (lf 1384489) (lf 1022431475628900388) (lf 1384489) (lf 1384489)) (node (lf 51132727140421) (lf 936836689597956128) (lf 51132727140421) (lf 51132727140421)) (lf 14020088513050675347548) (lf 17046757502))) (node (node (node (lf 598033) (lf 125356003328046) (lf 598033) (lf 598033)) (node (lf 7010555477762724118670) (lf 828740400520003598) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1892579) (lf 1044957171689521208) (lf 1892579) (lf 1892579)) (lf 3244337)) (node (node (lf 11879587985) (lf 983118) (lf 11879587985) (lf 11879587985)) (node (lf 135802505322647) (lf 846764694902669332) (lf 135802505322647) (lf 135802505322647)) (lf 7315693645) (lf 3252619)) (node (node (lf 10551816850382935736334) (lf 124805307432980) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105015844192430) (lf 6789122479731647971354) (lf 105015844192430) (lf 105015844192430)) (lf 2056371) (lf 12080701492)) (node (node (lf 12416524453) (lf 1022431477239513148) (lf 12416524453) (lf 12416524453)) (node (lf 1062963875027648652) (lf 828752497564123172) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 9445881521099734106302) (lf 138547525812302))) (node (node (node (lf 10403029131) (lf 12080300084) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 7674566188674247294990) (lf 11879686289) (lf 11879686289)) (node (lf 1892455) (lf 1153035866567475262) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 10182836929063844724740) (lf 138553901154406) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416630964) (lf 104459779162132) (lf 12416630964) (lf 12416630964)) (lf 7449927727) (lf 3383707)) (node (node (lf 29140078338083) (lf 846759199962005526) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369543875) (lf 1153025968546758682) (lf 15369543875) (lf 15369543875)) (lf 16443547829) (lf 1135007170716205110)) (node (node (lf 11745452171) (lf 5903597691702104670220) (lf 11745452171) (lf 11745452171)) (node (lf 14027432081) (lf 140752387866660) (lf 14027432081) (lf 14027432081)) (lf 3383707) (lf 126452897874022)))) (node (node (node (node (lf 1597575) (lf 8053768222) (lf 1597575) (lf 1597575)) (node (lf 130304812916909) (lf 7231844329804901122060) (lf 130304812916909) (lf 130304812916909)) (node (lf 104576584816600607743361050) (lf 1153022671488221232) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293461)) (node (node (lf 43432789811215) (lf 981884782378696758) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325524332597) (lf 846754801445732366) (lf 64325524332597) (lf 64325524332597)) (node (lf 15638241449) (lf 17181687900) (lf 15638241449) (lf 15638241449)) (lf 3473755)) (node (node (lf 50031738740763) (lf 1022401787203895308) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064504365) (lf 6789149499130388987926) (lf 33539064504365) (lf 33539064504365)) (lf 17248886993) (lf 138547525812254)) (node (node (lf 56628540203047) (lf 1022420480244023328) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 1153022670414479392) (lf 6107553867) (lf 6107553867)) (lf 1693419988264484920) (lf 15301910628))) (node (node (node (lf 122887) (lf 9371864818334892130348) (lf 122887) (lf 122887)) (node (lf 91277957943849737030778894) (lf 1153024868095590412) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966988961) (lf 855785090444673080) (lf 14966988961) (lf 14966988961)) (lf 3162407)) (node (node (lf 3288473613) (lf 1135009369001230394) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 122055320895502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1941707) (lf 3260777)) (node (node (lf 12617777292) (lf 1022408384407977998) (lf 12617777292) (lf 12617777292)) (node (lf 69823216705591) (lf 999906879482658838) (lf 69823216705591) (lf 69823216705591)) (lf 811091) (lf 918829990555516974)) (node (node (lf 7046766631) (lf 1022431475763118118) (lf 7046766631) (lf 7046766631)) (node (lf 59928820162573) (lf 122056528855072) (lf 59928820162573) (lf 59928820162573)) (lf 114852565098911132447113276) (lf 981896878013235276))) (node (node (node (lf 79791760605869320014184452) (lf 981880382318821422) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715618958) (lf 122055320305678) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 57731139018789) (lf 1153025970828460092) (lf 57731139018789) (lf 57731139018789)) (lf 3522869)) (node (node (lf 1204243) (lf 15301640278) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 140748226035732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315497005) (lf 3449251)) (node (node (lf 158331889238040) (lf 124806918242324) (lf 158331889238040) (lf 158331889238040)) (node (lf 139650796011694) (lf 999889287564787738) (lf 139650796011694) (lf 139650796011694)) (lf 9224480056518695862450) (lf 1026919680013271092)) (node (node (lf 15637881001) (lf 124809469460540) (lf 15637881001) (lf 15637881001)) (node (lf 43435743043599) (lf 855774095328395300) (lf 43435743043599) (lf 43435743043599)) (lf 17249067261) (lf 8926462038))) (node (node (node (lf 11476787339) (lf 12080578612) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 6789140487533087719438) (lf 3959857203) (lf 3959857203)) (node (lf 108203214782563847118798886) (lf 140752388079678) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162439)) (node (node (lf 47830836387863) (lf 139654889193596) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 122059749982228) (lf 1531963) (lf 1531963)) (lf 1958119) (lf 3506559)) (node (node (lf 88255274378863047984037892) (lf 1022431474689376278) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151028807) (lf 140747823874074) (lf 56630151028807) (lf 56630151028807)) (lf 8121147479) (lf 102263507566650)) (node (node (lf 33538124898341) (lf 8559928838321111941132) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107586627) (lf 999895885439959078) (lf 6107586627) (lf 6107586627)) (lf 3260681) (lf 139647037456504)))) (node (node (node (node (lf 1335443) (lf 100067101294636) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 6493992581253686394892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1126021967331868874) (lf 1153025970023153712) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3408159)) (node (node (lf 81605370723237347941498886) (lf 12482887738) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337364) (lf 999903580410855438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 893003) (lf 3277149)) (node (node (lf 14698111115) (lf 1022413881831981068) (lf 14698111115) (lf 14698111115)) (node (lf 1423171021246464044) (lf 6936804516513626652694) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 1153052362330144976) (lf 11543814188)) (node (node (lf 88859811120685952419553286) (lf 124805307924512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698520779) (lf 855771896305139744) (lf 14698520779) (lf 14698520779)) (lf 1007707) (lf 15436144742))) (node (node (node (lf 1171591) (lf 9298194935630231552044) (lf 1171591) (lf 1171591)) (node (lf 105015240155303) (lf 999906878811570188) (lf 105015240155303) (lf 105015240155303)) (node (lf 2105505) (lf 1153029269094957112) (lf 2105505) (lf 2105505)) (lf 3326247)) (node (node (lf 5436219409) (lf 119860458373196) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 1153049057485979662) (lf 105015777091751) (lf 105015777091751)) (lf 1958059) (lf 3506539)) (node (node (lf 18144022421519) (lf 1022425976594284558) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638307647519) (lf 999913476552523798) (lf 34638307647519) (lf 34638307647519)) (lf 2023669) (lf 1026916381612605486)) (node (node (lf 3825606697) (lf 846777891659677752) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 1153049058693939232) (lf 114912724082829) (lf 114912724082829)) (lf 2089087) (lf 1135019265209892940))) (node (node (node (lf 1384581) (lf 981880384332185646) (lf 1384581) (lf 1384581)) (node (lf 11215841098488869093392) (lf 675618015605342222) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130307766132933) (lf 1153030368875036732) (lf 130307766132933) (lf 130307766132933)) (lf 3277113)) (node (node (lf 5570256915) (lf 125358956118106) (lf 5570256915) (lf 5570256915)) (node (lf 1515577) (lf 91265639432212) (lf 1515577) (lf 1515577)) (lf 1941677) (lf 3219847)) (node (node (lf 1319057) (lf 124808529051668) (lf 1319057) (lf 1319057)) (node (lf 13624729795) (lf 7674674281662374150170) (lf 13624729795) (lf 13624729795)) (lf 8121131061) (lf 837769595174993974)) (node (node (lf 3959791659) (lf 124809469542470) (lf 3959791659) (lf 3959791659)) (node (lf 44535523156041) (lf 882795693092667428) (lf 44535523156041) (lf 44535523156041)) (lf 3162371) (lf 1035947770123173978))) (node (node (node (lf 1155085) (lf 1135006070466002996) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 6789149494732342476814) (lf 12282405043) (lf 12282405043)) (node (lf 135805189808295) (lf 1153030369411907652) (lf 135805189808295) (lf 135805189808295)) (lf 3490127)) (node (node (lf 10134634630) (lf 1144040757645852758) (lf 10134634630) (lf 10134634630)) (node (lf 94905178115550791936065562) (lf 6789095455934860443670) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16040911023) (lf 94567060045854)) (node (node (lf 125905692565667) (lf 1022407285701640218) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457193447558) (lf 6789140497428692369440) (lf 126457193447558) (lf 126457193447558)) (lf 8523800631) (lf 1135009369739460666)) (node (node (lf 33538124849165) (lf 828739301008375820) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569923) (lf 828753597075750950) (lf 14698569923) (lf 14698569923)) (lf 3195149) (lf 12080021534))))) (node (node (node (node (node (lf 1138821) (lf 704542) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 7231799293808627335180) (lf 97318390292645) (lf 97318390292645)) (node (lf 1540295949585891398) (lf 1153024869840420902) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3211535)) (node (node (lf 11610988683) (lf 119858981978166) (lf 11610988683) (lf 11610988683)) (node (lf 12282388643) (lf 6936804512115580141582) (lf 12282388643) (lf 12282388643)) (node (lf 9076870067985174806694) (lf 1153035867104346182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293521)) (node (node (lf 3825410071) (lf 1144039658134372452) (lf 3825410071) (lf 3825410071)) (node (lf 105015911276699) (lf 7674566193072293806102) (lf 105015911276699) (lf 105015911276699)) (lf 17248936113) (lf 112159246352414)) (node (node (lf 125906229502117) (lf 1022425977399590938) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 8560036935707285307424) (lf 7047028807) (lf 7047028807)) (lf 17114783927) (lf 1105998))) (node (node (node (lf 172037) (lf 119858310889516) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 999889286625263628) (lf 1433647) (lf 1433647)) (node (lf 191321265094732) (lf 140752387964976) (lf 191321265094732) (lf 191321265094732)) (lf 3244321)) (node (node (lf 95667109314694) (lf 12483231802) (lf 95667109314694) (lf 95667109314694)) (node (lf 1098979476296319140) (lf 1153029266276384782) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 811083) (lf 3424613)) (node (node (lf 12684894363) (lf 1044959917515800588) (lf 12684894363) (lf 12684894363)) (node (lf 12685058221) (lf 999902481436082198) (lf 12685058221) (lf 12685058221)) (lf 1153051262549885104) (lf 981879285827190828)) (node (node (lf 6715398561535624495238) (lf 846766896543399972) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 999906880153747488) (lf 1679437) (lf 1679437)) (lf 2056379) (lf 17046683653))) (node (node (node (lf 204805) (lf 112161863598126) (lf 204805) (lf 204805)) (node (lf 105015105904783) (lf 122055186677772) (lf 105015105904783) (lf 105015105904783)) (node (lf 811075) (lf 122058139467832) (lf 811075) (lf 811075)) (lf 3506479)) (node (node (lf 10805715085) (lf 704590) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 122056125661204) (lf 100617327796375) (lf 100617327796375)) (lf 1663147) (lf 3391859)) (node (node (lf 34636696870927) (lf 140754333843470) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551866551) (lf 1044957169407819798) (lf 140200551866551) (lf 140200551866551)) (lf 2023651) (lf 12080021509)) (node (node (lf 12416524455) (lf 882808887701962812) (lf 12416524455) (lf 12416524455)) (node (lf 936861435992506508) (lf 7231916400593078714404) (lf 936861435992506508) (lf 936861435992506508)) (lf 14093884496544902529086) (lf 126452897726542))) (node (node (node (lf 1812045835) (lf 837768491972378676) (lf 1812045835) (lf 1812045835)) (node (lf 11879702697) (lf 999883789201260558) (lf 11879702697) (lf 11879702697)) (node (lf 9003074085041039229092) (lf 891817185998585918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473723)) (node (node (lf 14161240211) (lf 138553766936676) (lf 14161240211) (lf 14161240211)) (node (lf 94300641405253634983526424) (lf 103360267517972) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 15906480301) (lf 3473789)) (node (node (lf 11476983971) (lf 1022405086409916438) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1153024869035114522) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2072821) (lf 100064618528822)) (node (node (lf 11611234443) (lf 140754334580840) (lf 11611234443) (lf 11611234443)) (node (lf 1513254010252492816) (lf 122056797290532) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3416479) (lf 125353386246244)))) (node (node (node (node (lf 1138823) (lf 983070) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 8559964867118130970636) (lf 97318390243469) (lf 97318390243469)) (node (lf 12765696388745191374922) (lf 1153035864956862502) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3195157)) (node (node (lf 13758734477) (lf 1135007169977630774) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 999900281875922958) (lf 1482805) (lf 1482805)) (node (lf 13282128667113555558440) (lf 122059750080592) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359067)) (node (node (lf 1269787) (lf 1022395190134030348) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 6789140491931134230550) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 17248919761) (lf 125353251864606)) (node (node (lf 8412526040113556504708) (lf 1022413883174158368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 7010591498306157215776) (lf 1663051) (lf 1663051)) (lf 13872496543863466164280) (lf 14630821978))) (node (node (node (lf 1351813) (lf 138550008840236) (lf 1351813) (lf 1351813)) (node (lf 25841409253391) (lf 7010591487311040937996) (lf 25841409253391) (lf 25841409253391)) (node (lf 2105567) (lf 999902483717783608) (lf 2105567) (lf 2105567)) (lf 3195173)) (node (node (lf 3288473615) (lf 981886981401952314) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930791) (lf 999913476015652878) (lf 34638441930791) (lf 34638441930791)) (lf 1958125) (lf 3424615)) (node (node (lf 12617777306) (lf 1022401787338113038) (lf 12617777306) (lf 12617777306)) (node (lf 1564735) (lf 1153025968278323222) (lf 1564735) (lf 1564735)) (lf 958515) (lf 837765197128482862)) (node (node (lf 2751782949) (lf 124805576359972) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 999913477223612448) (lf 44535388872717) (lf 44535388872717)) (lf 14020088513050675347516) (lf 112159112151116))) (node (node (node (lf 335897) (lf 11677925422) (lf 335897) (lf 335897)) (node (lf 8781505959783715651750) (lf 846754799297921038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1859779) (lf 140752388030520) (lf 1859779) (lf 1859779)) (lf 3260721)) (node (node (lf 14027071633) (lf 16912449614) (lf 14027071633) (lf 14027071633)) (node (lf 135801968320663) (lf 936836688792256532) (lf 135801968320663) (lf 135801968320663)) (lf 7315693613) (lf 3375481)) (node (node (lf 1318945) (lf 124805575901204) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298414) (lf 720660608948895770) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1859795) (lf 918833288956182580)) (node (node (lf 15637749925) (lf 103360737542204) (lf 15637749925) (lf 15637749925)) (node (lf 44535523139655) (lf 1153022670682914852) (lf 44535523139655) (lf 44535523139655)) (lf 9445881521099733975230) (lf 119855827861590))) (node (node (node (lf 11476770955) (lf 119858847760436) (lf 11476770955) (lf 11476770955)) (node (lf 797232803100295312) (lf 720654011879129102) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 61029942616103) (lf 122058542121022) (lf 61029942616103) (lf 61029942616103)) (lf 3547567)) (node (node (lf 1243022085866012676) (lf 139653412798566) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101717040857256) (lf 122058541875220) (lf 101717040857256) (lf 101717040857256)) (lf 8523735119) (lf 3408255)) (node (node (lf 29140078370853) (lf 1022420479572934678) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369609413) (lf 1153030366593335322) (lf 15369609413) (lf 15369609413)) (lf 2007221) (lf 12483338298)) (node (node (lf 12550758563) (lf 6051171644292049518604) (lf 12550758563) (lf 12550758563)) (node (lf 1712273) (lf 1153049058962374692) (lf 1712273) (lf 1712273)) (lf 3178761) (lf 1135033558995271782)))) (node (node (node (node (lf 1204363) (lf 95669054717996) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 7674566187574735667212) (lf 130304007577741) (lf 130304007577741)) (node (lf 12765696388194831515674) (lf 846773493143404592) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326229)) (node (node (lf 43433863667727) (lf 9298140897932261146678) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638464533) (lf 999902480899211278) (lf 31339638464533) (lf 31339638464533)) (lf 128108541542568) (lf 3490139)) (node (node (lf 12550627475) (lf 1022405085738827788) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 1153012774138593302) (lf 68723570860085) (lf 68723570860085)) (lf 17248886961) (lf 139646903238686)) (node (node (lf 88858040197222780681601030) (lf 1022421579755667488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107521091) (lf 846764697050382368) (lf 6107521091) (lf 6107521091)) (lf 1693419988130267192) (lf 15301927012))) (node (node (node (lf 188423) (lf 1135001672419491884) (lf 188423) (lf 188423)) (node (lf 97318524510375) (lf 855760901188861964) (lf 97318524510375) (lf 97318524510375)) (node (lf 17248805025) (lf 999903583229427768) (lf 17248805025) (lf 17248805025)) (lf 3211559)) (node (node (lf 5435957261) (lf 9372080998813587701818) (lf 5435957261) (lf 5435957261)) (node (lf 93696104703966975552176150) (lf 140747018567694) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1941675) (lf 3359083)) (node (node (lf 18144022454295) (lf 1022418280012775438) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638576082975) (lf 999907978994302998) (lf 34638576082975) (lf 34638576082975)) (lf 811059) (lf 95666571952174)) (node (node (lf 3288670245) (lf 140754334040102) (lf 3288670245) (lf 3288670245)) (node (lf 51132458639373) (lf 140748226527264) (lf 51132458639373) (lf 51132458639373)) (lf 1153060609606975724) (lf 1026932874152804428))) (node (node (node (lf 1187975) (lf 1035923578652573742) (lf 1187975) (lf 1187975)) (node (lf 8781505959233624260750) (lf 140747017977870) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 107598678076773038304280644) (lf 999906882032795708) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424567)) (node (node (lf 1543675923) (lf 983126) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 792723697592205332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1941733) (lf 3473785)) (node (node (lf 158331889238032) (lf 103360737280020) (lf 158331889238032) (lf 158331889238032)) (node (lf 4765294659) (lf 1153018271965249562) (lf 4765294659) (lf 4765294659)) (lf 2007157) (lf 1026919677798285319)) (node (node (lf 8560118009301034123428) (lf 1044938474623098940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920481182758551566) (lf 999903581887250468) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 17249067261) (lf 9060679766))) (node (node (node (lf 13624270987) (lf 138550545711156) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 6936714440123032567822) (lf 3959873587) (lf 3959873587)) (node (lf 108203214782563297027211302) (lf 7674737355146901635140) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227975)) (node (node (lf 47832447049751) (lf 1035947767908483150) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558541550665770) (lf 14898921492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 2089199) (lf 3539327)) (node (node (lf 88255274414891845003001860) (lf 122055857823766) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 140752387784730) (lf 56630687948871) (lf 56630687948871)) (lf 8121147447) (lf 102263641784378)) (node (node (lf 33538393350181) (lf 1152999579327774732) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794259) (lf 8560081975002093977638) (lf 1794259) (lf 1794259)) (lf 3293449) (lf 1144052852877934716)))) (node (node (node (node (lf 1597587) (lf 102266124582956) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 6789140486433576091660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1126021967331868826) (lf 1153029268558086192) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3490079)) (node (node (lf 96216999387275) (lf 12482953274) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447589) (lf 1153025967741452302) (lf 103916265447589) (lf 103916265447589)) (lf 892971) (lf 3318163)) (node (node (lf 14698373275) (lf 1022418279878557708) (lf 14698373275) (lf 14698373275)) (node (lf 103916399665325) (lf 828744800982728726) (lf 103916399665325) (lf 103916399665325)) (lf 1153052362330144944) (lf 11543830572)) (node (node (lf 127005875314855) (lf 124809469231136) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980235) (lf 999903581618815008) (lf 13758980235) (lf 13758980235)) (lf 1007675) (lf 1089656))) (node (node (node (lf 1237127) (lf 1135001672419835948) (lf 1237127) (lf 1237127)) (node (lf 97318524477583) (lf 891789698207891468) (lf 97318524477583) (lf 97318524477583)) (node (lf 17248690337) (lf 1153030368606601272) (lf 17248690337) (lf 17248690337)) (lf 3375405)) (node (node (lf 9731956877) (lf 125358016593996) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091735) (lf 846759197344448532) (lf 105015777091735) (lf 105015777091735)) (lf 1859787) (lf 3539307)) (node (node (lf 34636831121431) (lf 1022431474152505358) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216672815) (lf 8560226081394077073430) (lf 69823216672815) (lf 69823216672815)) (lf 2007267) (lf 1035923580867362862)) (node (node (lf 7046832169) (lf 1022420481854636088) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 6789149506826970382372) (lf 112713566560397) (lf 112713566560397)) (lf 1720444884832141422) (lf 1144026464598868044))) (node (node (node (lf 1384593) (lf 9298140893534214635566) (lf 1384593) (lf 1384593)) (node (lf 1369121227842846736) (lf 999881590177972238) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 130307766132901) (lf 1153035866433257532) (lf 130307766132901) (lf 130307766132901)) (lf 3309881)) (node (node (lf 10403111059) (lf 14630715482) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 96763197653012) (lf 66524279136309) (lf 66524279136309)) (lf 16980484325) (lf 3375485)) (node (node (lf 2617548835) (lf 15234465812) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 828747000005984282) (lf 14161600707) (lf 14161600707)) (lf 8389566565) (lf 12214902838)) (node (node (lf 3959808043) (lf 140754334302278) (lf 3959808043) (lf 3959808043)) (node (lf 44535523155985) (lf 999906880422182948) (lf 44535523155985) (lf 44535523155985)) (lf 3195139) (lf 119855693889626))) (node (node (node (lf 9887652990688889487364) (lf 102266795671606) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550840499) (lf 747675609643401230) (lf 12550840499) (lf 12550840499)) (node (lf 9076870068535266394310) (lf 999913479639531588) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178833)) (node (node (lf 12215050374) (lf 1026940569861783642) (lf 12215050374) (lf 12215050374)) (node (lf 94905178124557991190806554) (lf 693636812161368086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 17114718383) (lf 95666571690014)) (node (node (lf 125906229436579) (lf 1022408385213284378) (lf 125906229436579) (lf 125906229436579)) (node (lf 126457193447558) (lf 6936714450018637217824) (lf 126457193447558) (lf 126457193447558)) (lf 7986798679) (lf 13690830853)) (node (node (lf 90671650296583557193433100) (lf 882782497342128140) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698569875) (lf 8560118003799113007142) (lf 14698569875) (lf 14698569875)) (lf 3244301) (lf 12214255646))))) (node (node (node (node (node (lf 1204357) (lf 14630469662) (lf 1204357) (lf 1204357)) (node (lf 103915728511147) (lf 7305586270103599759372) (lf 103915728511147) (lf 103915728511147)) (node (lf 12618104419007622332438) (lf 855775194840023078) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244303)) (node (node (lf 13758472331) (lf 125356540198966) (lf 13758472331) (lf 13758472331)) (node (lf 12282388627) (lf 7010591488410552565774) (lf 12282388627) (lf 12282388627)) (node (lf 1908841) (lf 122059078991942) (lf 1908841) (lf 1908841)) (lf 3342673)) (node (node (lf 2214797333) (lf 1135033558257041510) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 720658409925640214) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040730801) (lf 9060335646)) (node (node (lf 6641602578041397330052) (lf 1022431474957811738) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 792721501521838112) (lf 5436416069) (lf 5436416069)) (lf 16577781943) (lf 1089622))) (node (node (node (lf 303109) (lf 125355869110316) (lf 303109) (lf 303109)) (node (lf 34637904994343) (lf 6789194529629104635916) (lf 34637904994343) (lf 34637904994343)) (node (lf 17114587355) (lf 7010609525898806263864) (lf 17114587355) (lf 17114587355)) (lf 3277089)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (node (lf 1098981675319574692) (lf 999907978457432078) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 811051) (lf 3457381)) (node (node (lf 12684845197) (lf 124804099375118) (lf 12684845197) (lf 12684845197)) (node (lf 16980091061) (lf 1153024868766679062) (lf 16980091061) (lf 16980091061)) (lf 974965) (lf 1026915281966759980)) (node (node (lf 8486285992611741450374) (lf 1022420480512458788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 1153029267484344352) (lf 44535388921869) (lf 44535388921869)) (lf 2072701) (lf 17046741118))) (node (node (node (lf 204817) (lf 11677581358) (lf 204817) (lf 204817)) (node (lf 105015105872015) (lf 140746884349964) (lf 105015105872015) (lf 105015105872015)) (node (lf 811043) (lf 1044936275599786040) (lf 811043) (lf 811043)) (lf 3522863)) (node (node (lf 11879456909) (lf 14630469710) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 738678302235164692) (lf 105015642742935) (lf 105015642742935)) (lf 9224444023323630321834) (lf 3424627)) (node (node (lf 34636696838159) (lf 124804636262420) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551866543) (lf 140752387751958) (lf 140200551866543) (lf 140200551866543)) (lf 2023635) (lf 12080685108)) (node (node (lf 15637749927) (lf 891816086956720188) (lf 15637749927) (lf 15637749927)) (node (lf 1062963875027697804) (lf 792723700545093668) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 140204310257855) (lf 8926462030))) (node (node (node (lf 1812062219) (lf 112162266251316) (lf 1812062219) (lf 1812062219)) (node (lf 11879702673) (lf 1153006176531857422) (lf 11879702673) (lf 11879702673)) (node (lf 9003056068993060733092) (lf 1153030369009254462) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522875)) (node (node (lf 945853788618670227) (lf 139653278580836) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101717107974313) (lf 140750105313300) (lf 101717107974313) (lf 101717107974313)) (lf 8523735143) (lf 3506557)) (node (node (lf 8338730055520019054755) (lf 1022407285433204758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 855768597770256410) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980549813) (lf 981884783385329718)) (node (node (lf 11745452195) (lf 639588114242846732) (lf 11745452195) (lf 11745452195)) (node (lf 1513254010118275088) (lf 1044925280483508260) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3514795) (lf 1135032459349426276)))) (node (node (node (node (lf 1204359) (lf 16912449566) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 1153003977374351372) (lf 130304007577765) (lf 130304007577765)) (node (lf 12765696388745191374874) (lf 828759094633889840) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3227925)) (node (node (lf 7527046280383705464964) (lf 100063611895862) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538930286629) (lf 8560117990604973473806) (lf 33538930286629) (lf 33538930286629)) (node (lf 15638257893) (lf 140752388227152) (lf 15638257893) (lf 15638257893)) (lf 3391835)) (node (node (lf 50029859659795) (lf 124803965157388) (lf 50029859659795) (lf 50029859659795)) (node (lf 9224227823600260169882) (lf 6936714444521079078934) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 17248919729) (lf 126452897726494)) (node (node (lf 8412526040113757855876) (lf 1022418281220735008) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5302231115) (lf 828750298540867616) (lf 5302231115) (lf 5302231115)) (lf 1693419988264583224) (lf 14630469639))) (node (node (node (lf 1613957) (lf 139649520484396) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 999900281741705228) (lf 34637770711055) (lf 34637770711055)) (node (lf 1826977) (lf 1153024871048380472) (lf 1826977) (lf 1826977)) (lf 3260709)) (node (node (lf 5435957263) (lf 9298140900131284402234) (lf 5435957263) (lf 5435957263)) (node (lf 31339772698647) (lf 8560226076996030562318) (lf 31339772698647) (lf 31339772698647)) (lf 1941731) (lf 3457383)) (node (node (lf 103364831690892) (lf 1022405085873045518) (lf 103364831690892) (lf 103364831690892)) (node (lf 34638576148527) (lf 7674728322658879438870) (lf 34638576148527) (lf 34638576148527)) (lf 974931) (lf 11678031918)) (node (node (lf 3288670247) (lf 846767996055027750) (lf 3288670247) (lf 3288670247)) (node (lf 59929625501773) (lf 8560226086891635212320) (lf 59929625501773) (lf 59929625501773)) (lf 14020088513050675216444) (lf 112159246368844))) (node (node (node (lf 598041) (lf 138550143057966) (lf 598041) (lf 598041)) (node (lf 8781442908838841073806) (lf 936826793187508238) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1859747) (lf 855787289467928636) (lf 1859747) (lf 1859747)) (lf 3309873)) (node (node (lf 14027202705) (lf 17046683726) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 87967104499732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389501005) (lf 3408249)) (node (node (lf 1297054836638023696) (lf 124805710135316) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 139650796044470) (lf 999887088541499418) (lf 139650796044470) (lf 139650796044470)) (lf 1859763) (lf 98964972617780)) (node (node (lf 12416589993) (lf 124807186972732) (lf 12416589993) (lf 12416589993)) (node (lf 44535523139599) (lf 846766896073637924) (lf 44535523139599) (lf 44535523139599)) (lf 9445881521099197104318) (lf 125353251864662))) (node (node (node (lf 13624254603) (lf 125356405981236) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 999887087736193038) (lf 1466419) (lf 1466419)) (node (lf 57731273252903) (lf 1044939574134669374) (lf 57731273252903) (lf 57731273252903)) (lf 3260741)) (node (node (lf 1243022086067363844) (lf 16912449656) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12416630952) (lf 122059078811668) (lf 12416630952) (lf 12416630952)) (lf 8523735087) (lf 3441023)) (node (node (lf 55528894341157) (lf 1022421579084578838) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 1153035864151556122) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8523817079) (lf 12483354682)) (node (node (lf 12550758539) (lf 6789041407241773760524) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 6789194543922755797030) (lf 1728595) (lf 1728595)) (lf 3211529) (lf 138547391594616)))) (node (node (node (node (lf 1335435) (lf 98967589650476) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 720652912367501324) (lf 103915460010125) (lf 103915460010125)) (node (lf 122610245066907) (lf 999902483180912688) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 81604190059559036492267526) (lf 9372080996614564446262) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538661720085) (lf 1153024868229808142) (lf 33538661720085) (lf 33538661720085)) (lf 909421) (lf 3539291)) (node (node (lf 14698111123) (lf 1022407284762116108) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 792716003963699222) (lf 68723570860077) (lf 68723570860077)) (lf 15638077617) (lf 139647037456414)) (node (node (lf 88859811084653856798556166) (lf 1022425977802244128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521035) (lf 999902482107170848) (lf 6107521035) (lf 6107521035)) (lf 1024123) (lf 15435874309))) (node (node (node (lf 319495) (lf 1135001672419557420) (lf 319495) (lf 319495)) (node (lf 105015240155307) (lf 1153025967607234572) (lf 105015240155307) (lf 105015240155307)) (node (lf 2105553) (lf 8560145035292481929272) (lf 2105553) (lf 2105553)) (lf 3227943)) (node (node (lf 3288604689) (lf 13690847308) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 1044957168870948878) (lf 105015777091763) (lf 105015777091763)) (lf 1958115) (lf 3391851)) (node (node (lf 18144022454287) (lf 846754801915494414) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216705583) (lf 1153030366324899862) (lf 69823216705583) (lf 69823216705583)) (lf 679987) (lf 95666572017710)) (node (node (lf 3825541157) (lf 846773493613166640) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947084) (lf 1044957170078908448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1153060609606975676) (lf 1035940073541779532))) (node (node (node (lf 1384583) (lf 1135002771931119662) (lf 1384583) (lf 1384583)) (node (lf 1450033) (lf 6789077437138304417806) (lf 1450033) (lf 1450033)) (node (lf 107598678076773038304280612) (lf 1153029269363392572) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473719)) (node (node (lf 1812111379) (lf 16912449622) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 90166127788052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2072813) (lf 3539321)) (node (node (lf 1297054836638023696) (lf 124807186710548) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 13356277955) (lf 6936804518712649908250) (lf 13356277955) (lf 13356277955)) (lf 8389599349) (lf 98964972961844)) (node (node (lf 1400875) (lf 1022431477373730878) (lf 1400875) (lf 1400875)) (node (lf 12322920480632667160590) (lf 1153025969217847332) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2105599) (lf 138547525812310))) (node (node (node (lf 11476885643) (lf 139650057355316) (lf 11476885643) (lf 11476885643)) (node (lf 3959840803) (lf 999889286759481358) (lf 3959840803) (lf 3959840803)) (node (lf 128108608413863) (lf 891820484533469252) (lf 128108608413863) (lf 128108608413863)) (lf 3375437)) (node (node (lf 84022336846697872777953286) (lf 138546787582030) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178124558541550665754) (lf 17180622868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1958063) (lf 125353386082309)) (node (node (lf 99517145063587) (lf 1044959918186889238) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 1153049058291286042) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523800679) (lf 981886982274367546)) (node (node (lf 26941055082509) (lf 675616911396077580) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 1153018272770555942) (lf 1728707) (lf 1728707)) (lf 3326217) (lf 11543085086)))) (node (node (node (node (lf 1597603) (lf 112161729380396) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 7231862344203410636812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1126021967331803290) (lf 1153030368069730352) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522847)) (node (node (lf 783705509597364358) (lf 119859250413626) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 846777897163571364) (lf 7674728318260832927758) (lf 846777897163571364) (lf 846777897163571364)) (lf 909411) (lf 3514795)) (node (node (lf 120409073868939) (lf 846753702403866636) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107381) (lf 999900282412793878) (lf 12685107381) (lf 12685107381)) (lf 1071986469257216176) (lf 918828890909671468)) (node (node (lf 100617059360931) (lf 1044959918857977888) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698504387) (lf 1153025968949411872) (lf 14698504387) (lf 14698504387)) (lf 2072827) (lf 1106040))) (node (node (node (lf 1368199) (lf 98967723868206) (lf 1368199) (lf 1368199)) (node (lf 105015240155279) (lf 1153030365653811212) (lf 105015240155279) (lf 105015240155279)) (node (lf 140752388227232) (lf 936849883737489464) (lf 140752388227232) (lf 140752388227232)) (lf 3457325)) (node (node (lf 10805715087) (lf 13691191372) (lf 10805715087) (lf 10805715087)) (node (lf 135802505339063) (lf 936831191234035732) (lf 135802505339063) (lf 135802505339063)) (lf 1859755) (lf 3285391)) (node (node (lf 34636831121423) (lf 122055320952846) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216672799) (lf 1153035863883120662) (lf 69823216672799) (lf 69823216672799)) (lf 2007251) (lf 95666572296238)) (node (node (lf 7046897705) (lf 855785090914435128) (lf 7046897705) (lf 7046897705)) (node (lf 114912724033677) (lf 7674593222366639472676) (lf 114912724033677) (lf 114912724033677)) (lf 14093884496544902529086) (lf 9060401230))) (node (node (node (lf 92368641507460) (lf 1135002771931463726) (lf 92368641507460) (lf 92368641507460)) (node (lf 1369121227708629008) (lf 1153003977508569102) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 134705812644005) (lf 122058407903292) (lf 134705812644005) (lf 134705812644005)) (lf 3359035)) (node (node (lf 12013723795) (lf 138553095848026) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 140749299908628) (lf 66524279119913) (lf 66524279119913)) (lf 15906676941) (lf 3391869)) (node (node (lf 11208532131) (lf 127558583386132) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 999900282681229338) (lf 14161633475) (lf 14161633475)) (lf 8389566517) (lf 12214919222)) (node (node (lf 11745468587) (lf 124809469624400) (lf 11745468587) (lf 11745468587)) (node (lf 1513254010252525640) (lf 1153030367264423972) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 3260675) (lf 1135026961925505114))) (node (node (node (lf 9887797105876965343236) (lf 112162400469046) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148170915) (lf 1153012773601722382) (lf 12148170915) (lf 12148170915)) (node (lf 9076870068535266394278) (lf 122058944774212) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211601)) (node (node (lf 100065692762246) (lf 1035947769116541018) (lf 100065692762246) (lf 100065692762246)) (node (lf 105016045559963) (lf 999883789738131478) (lf 105016045559963) (lf 105016045559963)) (lf 17248936169) (lf 100064618266654)) (node (node (lf 99517413531813) (lf 1022418280818081818) (lf 99517413531813) (lf 99517413531813)) (node (lf 15436669062) (lf 738678305993293856) (lf 15436669062) (lf 15436669062)) (lf 7986798647) (lf 13691297868)) (node (node (lf 90673421238059478307651620) (lf 76971988123660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728709) (lf 1153022670817132582) (lf 1728709) (lf 1728709)) (lf 3260685) (lf 12482723870))))))
set_option maxRecDepth 524288 in
private def p20708 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2a186c5a5061932de2cb8cb688d3112423445b98b3e16e22dac59f0b6936ae01d8daa9903165c6404d078b46341a6d1c02d1b45362e26d8d8a9a1700fc6854cdd805e33722edc5db000536be04f80731b5b01d42634b77957604dc5bb437d86fa11341ae8552993b109c1d1467b826604b4035808e88e7139c23945c58b3213b41ea85c5193a19ea6d5c0c31b510d6e1ad837a9b5301d40504da783d20d0c12841ff899a05bc0ff4c818b3616644814c09981232026d2c1e30642048c10f4da380ae00440c54aef95e6294c1e88aee9b432d34583814114d917ae2cb85ea9b3b3284350457f888613ac2bf8d9c9b3f15740ee8d9b866e366a6cec19308e5366e27785bf8b2e16fa6ccc55d099216b62cb85ac9b2f078c10e463f8d8218fa6cac02b005e0fa41e54d9385b60a7a2d7c5970b5d32d60ee8cb499e30bfc0954207840e131a5fcc3410e0119e61a28bf88b7f16b467885be8cbf1b0433c45eb8bd6197a6c8c3c90efd3026604846f18f5363e2ce81dd065e0bd26bec02b005a35f26c6c02d04fa0c7c1534d8b805600b413181df0439362625d85209acb35940294d8780a635940404d8589ee07a41a182549afb078c6be4d8380b2016c1364bf989ea172a5dec02d005e2ef45fe845317f13606279847e9aff0fd420142d185060b426bec32104411a9e36086a69af716842d2823f06a135e63ff833f10f935de27384709aeb10a421f45f18d9617c40294d738d0e0544335862a9ae31fe419b87fe9adf15742648441054a0a8c0b4831108ae16b46b6c6a50da61b8a6b5c23b034d185e36c86168d8b1b8436285389ad3098c38e4d679ace207418a88169acf0c5c18c88628be717cc029460d8db618326b2c9e50bdd339e31281588bf7339c2fd4d6387da017a6b0c8f3066e213a32ac6d30ca9357e2b086c78da61b1c29c46038db2180a6aec8a7066622226adc67f13cb1b6c2fd49dd8196017a38cc317062a1c624dac9e5136a11bc4ee4d598112087a314c64f02b21a7431445f38be603a435f86109aaf030c02f4d5589a2209a6a9c1db062e0be26a8c2631a9f13dc1284c9f8b3e327a6a4c2f91a921052656c321195935360928b9a9a970a2c1448d049a1f168427e8d0e9a93199c33686969a8f16842c184f90b9535162ce83330a5519de2cf86768d131b4c3444d4387ea106a6a0c69f0cf534fe33686668caf195c357c6c10d5d33d62ce833319e91ba62ce827506620bd22dfc6e90cbe16642df853105e934f666486dc9a770fc42064cfb888633ea69cc57709ce16f269bc1a3049d34d606080a09a670dd42384d3186d20082697c1cf05e1341e1cd83f50841326e2d28c99061a326c144828b1a0d34b619185a509ae327a676cced00a532662d284c503da07bc64c46598c4a1b2c32c465d8d3a1972695c4d90a351ae635c84aa9a5313d42e44d2789ee093236fc5a5083a154418745e58bca1b7a67fc59b0722133c67f45eb8bd61b742d64d2583d2131a690c4e51a41348e0f183211a43023410f468d8dd61a322e1c5990b85347e2b285b69a3b13b42e14d1b89ea173a295c57b0b81103e2cb86e90dda17ac2f286dd0d1e1044207849b0a5616aa07fc0dd01fd34661fb83f90041345e0e8826c9a2b16642d586471a2716642bb84e70b7d11d622184749a23174c2e54d0f868e172a686c3490b95342e225844f034d1ad62f586b509551a5625586dd0dd61ad22f3c5e70d29330626784230b32342c2d586dd0bd61a343748cc09a170e4c27685990a4e14ac2de8cc708193426370868e9a0f0e841cf80209a0b0e741cc8020998f331c347435f80f20d7c07280208d5b1ab43774d03889a113c0104d018af216f267fc6ed0bca1a3c37485eb0dba108c2d5852b081933f62cc85be8c8f33c437445e98bd2191a356c6d30d591ade35b84aa99f70dd423a4cf989561a4c36086b899ef02341104cf584ea0bd22dec5990b7919de2b285b4876f10341db868d0dd619da679c68d19e31bac36e46438d82190a677c0a5002a03ea676c6bf0be533ae1ab837a855300b40e0815f03150a7e14f8541055133a63068ce78db6188a672c0b1029d338e13e8306992f161c64b4479889611e42634ce182be062266fc56d054533460208cd08cc30c5c3304cdd889211341b74cd186b60de25c2c5a503c6131a5c0c1df19a12de65bc8b85035a2e025bcc1b303722de266dc03f038a017a66cc34b09fa0d3a66bc1bb05c5335620c84c699a70e6c2634cd189f6093a667c04100bd18b636d862c999b070401f815f035119ce36c867299970cd404a814899931bac32f4cc78bca1bb2659c4410ac213346594cc584fa0a9a231c44908c5330e2d1839b084133062cc84ed072616f4297840c997f044c17e4cbd88920db42344cb78abe134418c85ac9963166465e46618b3232dc2f586dd196219842f286ed197b17042e18527092e16b2658c2f70a5a32c265dc6ed19731b843304cb78b32197c37482f70a62170265ac27305e932ce0b7845899630be424e85ac995f1664346868f0bd6179436e86ed0b56125c2de4cad83c60c2a655c2dd0b1d32a61418352994f166427781d90b7e329625586ed0d6f1b8435b4ca38aae133c2d64ca18dd61ba264fc5650b7132762f386f2993710842a8830c993310841fd83fd0041325e22584fb0346121264ac5850ba1) (ReplayFast.packedGroup 6 0x38b40744e6581ae03a230cc6190c1a03a2731c2af02ba0662730c2810041397e03480bd014139762a7854505a9396e67e8e5999760bd272bc1e31b860c8413e8289043e088472ac1c90315394e2b68e5185460a9c0e581889c9f00bc02f459f8b4a167c726cd6710ea20b418988a69c9701a40474e498d3a1632723c82b062e2292722cd6d08a9390e29882f49c830afc15d8d8087c7019c04c43df87be012c1f14d7b818208fc6bd86d89c7f0af407e4d138aee344c35686c29c7b15dc6898dc51c771a74377417182ba05c271cc20d031138ae1418e2a9c6f02fc0514e3589de33f2719c1b919d938c61a381e91a1e15241874e2f8aae16ba716c5ff0c2138ae1a18e2983d20c3a713c56f0b81389626785b09c47078c19083069c4303d41594e1f8b0a0d142e5456182de158422b452b867e14aa70ec3410b81386e1a08e188d930c543644e1989de170a365c58509fa1b2a368c33503ba1b426e0c1df043d08ce0ef82508297052c11980b9070606bc12f81031b81385e08982fa8ba313f41a385d09c2b06141534e13863e09f46f48e07863e381a2f4c39309e20f5a255c095071e08cc2f484aa9c2316ac32385c09bfb17342e785491bf9383e252840c9c13157c2688e089c1b061414f4db5899e36d2705c18508c9195e32b82b09c130c642d94e0784fa0c2265ac4f1196938160f7830a8463025427882309c0717dc36e4e01898a087a6ffc393012a13c41ea4dfd89760c1a24fc49f0b7937ee04681329bf309f41514dc38642370a6fbc18509c211a264dc11d193537d61cd8dda9be704746614df183b609cc17d4def85b6163a6f6c2ff069d37ae13e85529bd30c340f48352995f15bc2ab8cae9bcf13242ae85aa9bcb01cc0524de383c6338a6f0c1ef1a31377e0bc821a9bbb0e6c20d4ddb89ca02341e34caf995e103424d84a10b56191c2de4dd9890e162a6ebc6470b590d5e1ab83789bab0fd46e9c36d080534c613f8d310805374609a8b2c9b9f037407d405386c619ac0294dcd8ab2115234fc69f0d99372e36286ec9b9301c404f4dc78bca1b3a6e2c559091216326e1c1e306191ac618f830c8d570e4c1f886ab0d6234246a0868b082a0f5c0a084069b83193c2f74dbf836617c26dec1e9060d36ee6da84109b7301c40524db78bde193c12e4db599e616ca239c1bf036211ca6d7c0711a69361e03880a09aef13f42e74d6f899e16aa6b5c4df0ad20db42314d5389ba19da6a4c5571a77133c2118d1119e616aa699c0c3014534461f8842307221032686ca71027a297a67bc393081933be1c884108d13077417e44058d12101265fc0c1014532d60ec86a48dd7008c6c346e18b2e35ba36dc59d1a910ede2cd83b68db300ec6d746d38afa34ca368c59d197d11ce22184728cf3168433c46cb8b423432364c59d19691b0e2218d768d8300fc6b546bf839e277235ec59d1aa51aee2cd8d3a8d7300f467746b389ca33da354c5a11a2114ae2cc852a88ab110422a4471888611c20b9c02702e505d6013817482e3009c0b8436580520d921b1c02906c50d9e014836680fb008c03e407f804601fa040c023010103de01a80f681d7009407540978066025a04dc033013502660198098832f00dc0cb4199806e06620cac037032903be01280ee833700dc0cd40ed804a03b2074c02501d10dde01c83768b8316642e046a38dc21a8a2fbc6eb0bed1a7e37586a88bbf1afc2ef466f8d7e19ba317c6bf0c5d17fe35f85fe8d071afc359464d8d7e193233ac6bf0d0518de36586368c1f1b2c307466d8d9619d2329c66d0ca5187e336861e8d171a7c345461d8d3e1872352c6c10d711a7636986d08ca31b4c32846718da61a92335c66b0ce11a1e33586868cd31a74334464f8d3a193a31cc69d0c7118c634e86308bbb1b6c2ee46998db61a622edc6d90bb518ce36c86328a731b2429c45f78d8614e2255c6bd095517d635d84aa80a717dc02945ef8bea014a2f6c5ef00a5178e2f680528007178c00145df8bbe000a2f0c5e1000517762ee80028ccf05a422c44a98cce19b437a8cfc85f30ce408982f70a6e166417c84a90a62128c67e8db38dda1a3e370868f082934762cc8d1c85eb167417a42fd8b3a0bf217bc59d05ed0bee2ce82fa8b57165c2d545b38b2e16ca2d8c5970b61328e2cb8ca28823166c20844158b361052206c59b0819104e2cd841288af110422b4459888211621adc04106b536a601d8da89a6b00ec69a4d8188963602691c4e51a45365626c8d94995b16946564d5183be354268dc5a11a3534a62d08d289a3f167c68f4ceb808233aa07fc03d01fd36c62768d0099c716946714ce1838233820d2c03f0349069e01f81a6835300fc0d4437b80820dea1bcc04106f10dfe020837e8b9b16842e645cb8b42172a2e7c5a10b9d17262d085c88ba316842e84c958b4232520c4c02d0311107e2d1841e883b168c20e430f8b4a0c3a20dc5a3083510862d184209a87168c6a145b78b3e16da0b3c44f02cd029601d80a4890b112c24240fb807a03ea07ec03d01f9028e01d80a2813f00ec04f40a180760282047c02b011d03e601e80f888cb112423244678892119a241c44b09051206225848088ff112c23f447d889611f20c3c02d030d063e016818e831700b40c5418d805a06321b7c02f06dd0c1e2d2830686131694184430b8b4a)) (q (ReplayFast.packedGroup 6 0x12a2784c0af1e113c662b78f189d0b040c7424dd58ad237527a4c2751e913cc60848f309dcb02bc7724ebf87123afa769c1ad1da51d5626d87549e9b041c0744e8783663a1a6e2c5711b893bee0e68efa831707340c542d7864e0b5a735c1cd1cd505c60d681708da713a43694ead89aa3ab271cc1c91c7111ce2bb84728d8715dc36146c183861b02354c4f50d5119e62c286789e9717641294ea183823a826bcc0c11af10bb601982ec9bef15ac6fb4ce1805a3382254c333095233d27a4c1db06660bd27a3c13b15193d161a28eae9e4b0a047924f439a0a352c08a830c9b83098c6e04f4199920bd224bc497093a396a79fc58709093cf60e7805e9e7707240c344678ad2119a79cc15d02e53cde0618d86831711840c54f3589b6147a799c0c11b913cc614a80ee8d3717fc34d4f2f895a12ec10d4f2d805e03241df805f00260dba326c64d0c4d3cae061809e9e1f03247874f2981861b6203bc07900ee131a793c5691e213c9613f80209e47007c0c44deb8b4a37aa790c119022a340a78fc2390cef030436c425389ae19da125c2530976092a78ec6f50b8518761418dbc829318740a44f1b817e361a30ec61d0de53c662ab85249e2f13cc23e40f781aa03da78ac1011ce13c4e4f28f009e2313542324f0f877e023a071c0e501c53c361d88f0b80c63c2a351c4df0d453c2e054807e832b05740ca45fb8bf601fa772c0671dc93c260a28ee49e0f005405042238186028210cc219096a088a782c42b085a148277dc46109293b1e763814e88bf15b422f40eb9df603aa781c0b507623c06032807e9dff074c02f461987ea108207bc1010c3203da77ec0bf0141026603180a901313a4674880fa9df71834311814e9df301a40504ef78c46056277ac0d519d10d8e1d58362856f0afc15b8552999f0734667471787ea107238ac7170e2a017a779c1d305e139e601c8e789de3001c007805e9ddf0014006805e9d1704241488cd71d1603ba776c35906dd014e01c835500a53bae0e984949dd3041c732406d80da01bc2634ee788c20dba75ec1c11d793b961e880988be700942f94ebf86aa11bc1bb43bb89b63afa121c02b018a017a11cc2390486131a101c0c9077601bc04741fd83fa1274101445f88be0aa2771c5ef0cba0b8a770c0e101f53b7e0e981cb08c93b7626c83c89af301cc11c809e99d3054467480e8937b01c46814331937a22a44458331102126f66bc833306721ff24d1c3390ff5255e4ab89a3137a0a5c4a94edb815624f276cc3ad016a020276bc46f10f13b5608080f781aa03da769c29702e13b2e30880e8817b02f47654ed1805a00ac1104e558892113c72a49a7817602b449e4957934e255c147894c934f0a4414a89a69d9f0a9c1754ecd8bda18340774ecb80d2027a764c05d05e117ee2fd81509d8f188430b80f692ff25fc4bd829512913b1601c803512e13b0e224844f039a062a760c1cd04393afe13585209c17112c226837a8eab09a40e9851c8bc71bb465c82f682af17c40ab447b8552093223bc6330bc5114e131851c86fb046c08b802086bb15ac70542ed806a297c4a18945006e29fc01c8aa906fa11ec3aa8e9108ee0d7417680f9058a067473a846308ce138475e42ed86ba00dc53f82ed152200dc53f835d055229e44a1894500722aa41be847b0eaa3a4423b8abb01f20b14229475580722aa401b8a7f06fa11dc55d847b06ba25144a185410ad20bb41548a9114f2114e73a845315490df61ae803714fe00f476082cd058a0b04548803714fe00e45548ceb154a0df42b482a914f23b0c55d845388a63afc3aa4ec3838e12521bec039155225141be4ec180722aa41bd801d01f13afe14a8a5486bb15b401b8a7f00722aa44a289431d7e0b34162835d0aa53afe07c801d1d2211ec1bd435d86ba0de20abc62502ad07160e281a89d7b057c0c34e0588d20734231411f823e381275dc0bf1b913ae62888507098d3ade1f884149d2b3a543664db59a22108c6da45259bae16f2291c525095a148a75ac4d907d2146a369c4430da533ce2a8841719320c3a209ccf30825339e2f88ce69cc30a3c22b4cbd86c211520f2c1e103ca3982351c569197919260e4826c84b302cc12c807d13ca192234fc6a30b1511c634f84709d67033c1364eb199fa128c17a4eaf85060c1a756c48f09e6146a71dce3b19f93aae21385c89d5307340c74ea78b421614752c27b0aa53a8e0ed82f49d43057c0d24de18aa23a3c6f0830c9d3f0e6c1cf836e9d3b0614270821a9d371634351c6a30d9d3a6614082a29d2f088c10f817903ca008274acca10b793a4e2af83150b59199e1b086669c1713847054e9181c2037c2a943cb81aa03aa1e2c3cb09660f126b9c0b91ae60f82747c28903da0c32746c2e31d1719743094e8987020d540748e7b06c53a1e237819685db071416082ec9d0b02c4011803501aa17ca741c4b5098a0f1a22dc4d908b53a0626a84949cff0e6c6a14e7d895a12e41e34e7b8cd6185273cc3850be111fe2c384fb034611fa73bc4b3098a086a16bc5670b710b3e16b8549059d0b960ae8047009218e432e863103320b9424481749ceb0ffc200855288b7116c1b74e4b817a392a071c0e30aa539ce00e83789ce303540744e6f87d20fb4727c36f0026393a736c163031539ae22f818a9cd30b0c15c85529ccf) (q (ReplayFast.packedGroup 6 0xc5437886a702e621bc43384c90ccd0d7680d81810aae1bbc34e81730aea09d42ce835d0ada116446d87930f2a168c1fa84030b1e3a7c16d84210d523a6408d81dd1a063d5442544598aae132422c435da036060465583150aea1bc40b985bb05e60aac437886d088213241fa900d107e0d3c7ab418199560c542ab86ef0d3a05cc199857520420b6c7068181201e364c433418182e615d465583150aae1bbc34e8dd90ad213847dd835d08ca118c3a5886d030205ec1b5837d86fa017c0ad812ca043155c80c86eea03f1bbc34e901d8aea0b742ad858ea0371bbc32a8173066616ec2ba827505e60aac46b834f101e03d415982db05ba21d42b68e9901f22cb42168b2a88a7136c27b845284b307e412c50198d3a163a7e3c4f31f8d11662b684410de21bbc353869d0d8e0fbc201836108b132f628f83c3090e32f27b0c36d1ec1364e6ec8d6a88b311642c781691b25405e1b78402a02b057c0c5485389da214a7d0c4cf1f41404e22084cb0b6d40460868d06a01f133c2118e10a01b07742db838d0d51402618b8caa8b6f167427781dd0d49159e2b385b69e9f156c7a74fcf8722329a37ac1d30a4512a61b0840282e70c4437a8cab095205cc158d00910e905ce188833304ea15d47e7869d0caa194434882dd0ab63d3c14d829905660ac40d981730c263c520b9c15d02e51b6e17c8cbb0db512a61888cab0dea12a2805c1df09ee098c12644a189421052804c32510593d2627b824e995715d42ab8cf48deb32ac2ad86f499570c4419982750aea3f3c34e8cab0deb1bd41938329102d1bd61888f491a7e1bd46a241738c7218c40cb8dc502e512a60ed84a909da2332803c4ed19f9215e277885699eb09d419984970b5a33d47fe500583be093a107c4b309721472102c205041e131a42bc4ed10ad12062798480a0070fa421f4087810e0e741e35001812a2a6a2f4c0950bd13ffe0f1826c9ffb125c6eb4cf58dba128c6648cf49ff71b943538f689c1f383c2da4ff981be03e27fac4db0a393a8e2798ff49c0712e412743fd81f203fc1fe44ab8676110c2554de78882380c6f34e0f8a7e106a354c33304ea10840868ea30b81055629d86a882a71b8c36e86c70d1a383a023c153008e05527fac4d51fe912ae0c984aa9fef077c74e4ea399760bf272dc3391d451a4619b84ef03ba396a252c1130b3a1b443488663094a10527fac48f0a393e761c98f9c880b10143774ff38976087a7f8c4ef1e313fbe26a84629fdb136c10e4eb1994233247584feb833e1a2a7f4c4ed0b793f9e26d821e9fcb12242b04d9b862e076c2688d9a9fc709cc7018e929fc304b4099806b02410a1e14282869fbf397c1274fdd83be3da27edc56308c9174e26b85d30b693f660b482989faf00b41534fd58dce35ba7e9c4d70b713f462c38d809f9f198c3778eb09f9b0c7c30e4fcb89ee34927aac4f71ea93f260e1826c8b9716142e54fc7891e147a7e2c3251f813f0e54c8b2902762e6a7e0c26303be34827dfc14d025536f61a38dbc9f7b13e423e4fbb805e00b42344fb9817e1b627dbc0ff1e8d0ff61fe8cc29f6b0fa46fa4fb383be08cc3458e5f1f63057c10e4faf87d213647d6c39b078d3eae08e81e90d613ea6247847e9f4f13dc1a94535894e14d417a4b9598be10d45ca4fa583d20c3c185828905163dd425c83a1073e1a2c01f80208d6309f43584fa3871617c27d0c38f0d493e7e0a08ab29f3b13c43524f9b807e01042424f99898a08727cbc32119353e560af82d49f27057c0d345fb863e326a2fac065016217ea203c57d08860e4c1ba84070be93d9e1428f669f230d8403d83c49f1f0c940468e831a413e36797851e9f17110c27486a4850f0a1c01044838b0e120a7afce4b0255129625286c684ff09fc7af46918b3a1a4434b86c71a7e129c17e46ab86ea1aac3694f89884e3d8a7afc1e11ebd325672f812e869313f41a48c949f0f00740904f8581c6048270ac08b078915ae2b58e1499a713646694f83818e023a7c0c1cf04d90d661ac83a2964b2c9409d8a949e8f2e447a38b1e9bc70c746f14f7f80ba0bba7bec1e906150f061de83c1098d38a61a38e289ef712b425c83c29ef3073c1774de98266031c33d4b2395262e5409d8b228c3b0d0c30e43099bd20c227bbc48702d21192238c4710b191b7e36f84c5083d3dd62a8830108411a2e1268d3504a911d627483750d5611d2203c68b080d3dce2348e05030d3dc626d85209bbf07846ef4f6f84f605e47b34f6d890e0b6c2c64f6b9b720294039830c9ed313dc13184db0a3a086c243816908ad3d9e0f3819f02cd115e264855d08ad3d9626d83e9011a1acc1e381791a093d8e1fd837d083a107c1fe83a100410fee1fd839f08353d861cd808d09ca0f22767cecf05413d7e0bc81669ebb09f46e1466787d2023474183c50cce1aca7adc3eb00bd3d662d68d3d0dd1387e26d81e30435195e70f84bb1e8915fe0c98657091215fa7abc4f703be098c26d824d0552086a7a0c6dd09463d027aac1df09b6131a36dc1130b86170425184a10a5e1b6a64bc379192d3d4e65b86471c3505262778095029233f27a8c283061936ee1c884231b75375e6eb8cfc8d933a4c69e86c89d4709cc1898ea29e9f0b742ba858c895713c42554ef582063bd2029c38100a533a60838ce8876f0e441db44a98af6) (ReplayFast.packedGroup 6 0x6dc22b46a38d4610dc21c8bb88d47323c21d8bac8d4322ac0b9888c8cb3042c0ac865905c5198e67f852a88ef31b409f8ab2833711dc0cd465b862e33d232acc15152608a4600465383b21ada251c5c30b82128c721465183ba3e722b5c5d70ad518e63788e1a8bc3136c79785208b7b18bc32d45918afa1aaa075c10701d515fe3768e1a8aeb142c263456b89ea3aaa271c4d91c1d126605f809e88db04fc55a446589b635621e4c0771f090b5e0fc8a46856b01c409042b387a22cfa14dc1bf19cd0a662b4836d078a38147ad423587d20f120bdcab902762d1a0b6c56f0b7905ae2b4846482a7070c0b282350349025e0318096823f00bc01d80c11e79044626c83e90a3d036e06d88f3030234b445440db830222a406d88e1023a0aac70982eb1a8a036c47088cf030222a408f811110a1047e40881811152036c470811d0f4e15d47d5887704e2054c3718655023e3e920a9c0db11c206044548fab10ee1eac3d38f97196e20ba08fc8d9065a3882088c811023a0aac112809506760f241a98a8703de01d408f8f75061d036e467817b11860e3c2678597030222a4155842305ae0bac6a2887701b62144408833b07920d4c08c8cad137e20bc65a86e51c11036e16b887704e235140bd88c30846133c46785570f521e940c088a9044a126418883210b6620bc371865105360a640b6816b1022155c26784230b661b8c34e86550dca197c1c785970aea36ec0a980db02220fcc2ef85e10c2218e478a82b3056a16440a2819708da3a1c1eb4499830222a40f482d710ee351415582eb02f6230c2118c2b188a0c6441784db04c6087c70f849909ee33347ef449984c6387c26d81e9043e126472f82a91701126627084fb04c6123c28f84311d450b5e0bd88c30846233c1c78557030222a415584e3093207a4358810d05ae104224cc27d08460e3c26785570b2e214424c882f196a14cc16b8cf689c705ec46184230aae1b946b743c990220aac4288353014a025419d8a8682f705ec4178557030222a415584e3079221dc29cc31f0ada0fbc66281cb05dd0f261388319196e1b8c328829902d205bc35188e682f7060445487ab0f4e0aac0bd808d09ca395c08a832103c6348435981c91eca3f04736849882f713940f183210d6602341b6817b1e860f22271c2db07de3512253c56d054d12661a98e2287df0c7c2b68df885af179c7ea427587e233da110c4d9195506060b9818105ae155c4288275044220bc26883170d5216b213ac32f02e6155c2ba8e9f10ee129c36486630992133c34e88e71b26230a110c18102e61eac3d382d70aae0aac2ba832503ca239c13a82db053e05a4110869f08ad08863d387ab03ca239c244822111d909d616b81730f4e1eac0f288e7099211042b6818110a20cbc2ab82ab04ea16742ba857f11da08842c686d50d9e1a9c362845507de12a2110c4f3064a15b424382211ef20a7c1518ea10a923602110c4db0a3a10dc79a41e5864a37dc110856b06d6079210ec0d50be506060b982d70aae060474f865302e6060443b82d71d3e35142ab82750b3a15d426d88d9043a15a424c853907e223847b088c309c6328a24cc443093223b42d6848f0dc63d5c232421d83020bcc155821c89c74064371418182e60b5c2ab82750b3a15d446c81810ca61eac3d3855709b6098c192835d1d3a1a846ef83f111c210b47b141818ada1eac3d3859d06220c5c0c0882f09b6077c1318fc5043e377c0428d190d420fc447085a30806337427146a18f4e1eac26d82631bbe077c10f80851a323f1446188e7088215b46f385f708461a8480b88e11ed210b41fd4653905e13440ed86529d3b077c1928fc506ba230c4738ffb19450d760ef8263064a3a7216bc17311e60d7443b855b05ad1a961c886a4843b098c0ef84db09ee0d3c80582330552397c10e435d864e0d72329cf59102114e62ad85390d8a194c3678f089eaf19447ec4f0985323ddc2c64e9f862a21da36dc3390db53a662668fe49c1f16947e54cd38b46334a706c0671e1134c626a8fc68dd315e48034561899a15822dac5d50b691b5e2a08d3089c73bb47aa42d782e60b5c479422189c20c946fb8185044215ac1b580851e490b5e2b281730aea135c7e982d70622351427181db1c1a1b5c2c686cf19721ba440846d782e6135c16b8d450aca3f4c188857504ea121c43b88e71fb605a436b4e0d82e635142ba82751c1a21da271c173105e0ca42718c9e9c1b05bc36bc2990ca61b5c2c74dd9891e35aa6c7c1070be516d62138d6d0b6a383c29d84b91d5535b621384ad09663aac2a3841a9aa7098c7d9418186220c5418b8877030220ba6a2c2dd10ed33662c18fbc99570fa429045cd839a0a7a2e4c5c919b2173246dc0f51659159e1938566917b17546a944dd89ba3eea425c05b005a0bbc14f46a99a7a129a2d5c2dd107d129e13a8d8e88c7077417a44599ada16aa1bec2631e6906061318ff682e735140c0817306bb135c64f418182e60ccc2ba827505e6406c65590090302359c2ab86ef0d3a167422c882706ba20948078d93103d0d762b6871b0e3a155c377869d07ea100c1b5858f05b60a7c0c1817d06f9060680d85570dda32e43778173066615d413a859d03020d74807846308b222f40468131021a0bf425386c707e2234a231c5750666155c80781811956)))) (q (q (ReplayFast.packedGroup 6 0xefc000802f0a9e14f4153810f0092047c79e82a3007a010432c821d12e224ac4b3896d07a20a5c3a8421d8002041c10e8f148cb30004151893d12e604ec77a42e3870633b2156c38519d90126790810f0002041c22784491c72255c07786130cba031c1df8659009202e415189c300d2342c17189b3055a027c11f89d68cb3043c0008107089e112471c89570a8b03bc10ec60d1ded043e790844f089238e408780c7077e0004017895b0172087401e8e0b1e7a017c4ac8953035600e41c18e12843b000479083bf12b602e422784491c7225344a3821d0a8a255c4a981a9036e253c1578658843b00040818f21077e256c0638cdd074a00bc08f8f3d124e010409d89590706087235fc0c11f091a6678985ec8c0b035c2f941c5826e07122fcc1371dc916e605b80b11235109601c803713610a8e05c8eda843b249c4ac895b038b0f446b9410f804a009c4a640c592ee0e144b84001884a10ec00089a11e4210e425e84af19ba0f1c72f894280033c8400080c51e4210e42258ceb085e277a062c44b19d6265c1e88999089211341b783a5077e245478585fd0c1e252c0958f151b9e2592000cf21089600040628ceb132d03167908fb3085e276a000cf21021e0714000843906e212dc04884bf0896256c10e89d7054603142dc89d91366095411788548b7306a415582c112e6051c07b42a393ae256c01289e1070a024401989c3037e042415189b9134e08ac6db42a39386256c017854f089614f415189ab054a0a5443c87511ec2070c4ee421d92b6153c225844f0a7a031436089d9043a270c15189ab054a0a5443c421d88961f1401786be818b12dc257851e8137040410e4001800202a405685b9077e145c48d4001889211341b783a5000217f478585f88003183c22484bf095e113c34c809b0002018c03385b9077e244c092890f043e3d040768dc112ad026e0628449089a0dbc1d2809b0c0a279403f85f987d216e6224844d06de248c25e84bf0a9e1124227853d1bb6048c2dc81291b8217e234cc449089a0dbc25e84bf0a9e113c29e85171eae376c09185b9025238e42fcc30d054e272c4ad869913550316224844d06de089474e8439136608a44dc81d1097a12bc1e380c51bb609b20e2c449089a26641df836f122a0e940118063015201fc2fe85f90c06026c11281c51d3a262c1148517131907163078033133e0e144a58f1512ca07144c78109037e17c20e2c8190582071240cc98b045e38fc4ca410f821e266c0878f2107b23d5c25e84bf0a9e1124227853d024616e4094830d139e257466e8ddb1ca21124227818d0d3226b2087c4bd07b23c8425f854f0892113c08784251eae048c2dc8129061a260c4a48cdd1bb6394c0c6897b0d330a5c432887b062e2062212c99d085a2682087c449089a043c1d2836e821f153425e810d08420e0c05784bf0a9e0f8433e86031dca38340878311061a226c08988c6821f02bc1f0867f0d321a04307809107b212f422484af089a0dbc1e38425021e264c094892f132a252c0748e3f1f75264e4c9842f13a53eee084898e9f67112c67543bf889211341df49df93be0f444ed44598aba132422c4cf7807a0374227844d005633da685c1c3047a342a7d5c065016601f27d2c1bd1cf13e6e031807c9f0b08fc6e44f81876202027bcc0a701413dde05c81509d1f08fc65f4e55806e06cc2f642a38a9e14f474782a31ca905c60fd81709eeb1e4c2b0871a9ed304ec496492f925e3d9609a8137125506a6225844f038606a2497c965028224ba4ecc9d91ec3278423789b2838b112c22781c49eb7036c4784e5d897e153c72e4f5991520cbc4454f57897a1124257844d078e0dba7a6c8f31d3f3a7c4544f418892112c77546718ce21b8c65b4f29824a38aa12fc1bb016e097a1dfc3bf06dd3c862a6853d08053976790830c8a8b15142a7844b089e0b4c3608e5c88b3116422a4f0991da0dd446745b9895e14f409485b89d3b071c6854e8f8892113c1058e8383920622203c3f1080d39b60008f4c937b03744de4bcf85220a545e74e59896a12ec28e4da789ee369a72bc391072622da724c0cb1f01390e72486e2995f0fc46574c87991a2acc1e88c869777323c64483d1157105b6276816c89f313e42c18f9a96ef2ddc5dd465389a2194a667c02d199d1a6e34d84249c470e5420a414986820522710c0c7019e3a0a709c10b19cd382618b81db066e381627785be9bf3108c6b74de7863214926efc57919f914b629685ac99f715f467d469583423cfa2f5c44109921a546cc42fb8bd60bea2dfc5bf1bbe14b472c4ddf99fa149c2df4dc1839a06226acc4f3089613547948d30957b0a240f6830e949b2af409d8a4c9a8b0e642714d2d964e04ec54b4d2b950a04ec58d4d2186d6100a250cca10d1a0fc42508d0099f713a467d4cf780d6008267ace8f1ca5332e19c8cfc892f125c7fe8f410b5932ae2b6802d0549036e06d888a982b175c6944b93823a0d2a332ca91164204ec5c9459d8b3a1992600c4f51a550f0e26c83c2970312243694a9387e2044c20a4a479a7a3662332c1130726194433286930da31b4429b84148c37044c1c98ccb0c36342465c84150a6e1a224dfc317105d22be26d8dc0912b13641f4839b07852236060823d1f911b0e24486c28d8b0cdc19e887c8d5722bc0b988948d53) (ReplayFast.packedGroup 6 0x3642194c33d064f0c9c17242fd80b20ca43d084d705fa14f438d42fd88d2077419b832905ca00ac3a3879d04e615bc71a86ed19720bf408681308653016419487a0867b01643d0432986521c6a087c315066e12fa02cc42508d212bc38d8059021e12dc65b86dd19420cf42b787e2867b3874386410f821e0c643a3410f83b213bc26e85991b3217ac372838f0d4e043c1d48cb30e9d043e6cc86e50c7e13740ec84cf040205bc3a34059800a1cbc25784dd084a0d2426784ef00b21c9c3bc81d9062e12f202cc4af09ba0d2438d855d088215b42678d9b0a320c44087875b00b215ec19e8fcf0eed14662ae8d9b03b213bc2b685990bd60e4402c8776895f00b4257856d0a320c746624519895e14643b6802f1bee137426780050f26367c397451986220b92257c4dd099e146423484af0d921d1a29eced103c61db2257c4af0ed914660028519066e1cba28cc4db000a2fe46be872c89bb36543bf44bf83ba381225ec3370b7d12de2128752895f136c6be4469800a1cba1a4c56d1b190a8e13881c483ff332465083390945026e2bd865a801700d404d400585463d2c25b84bf0ad2001423487e702de07fc016802f0691001625b82a309a612fc2aa856d095e12f400586dd194215a4002400b996e16b418b8742800b00140f88599001613b41c78db10ee61f3c0ed87190bd5002e002800b0ee205cc3b18c971a721f0a25ec4bd0f1a00ac08e812b085e1c5a25fc0590f1a12f67a584af05461e1c6a487a0896f362c38d44af895e10943f144af895e3d2c3f744af8546132c22887d3074a00142ae8d8b0e5612bc69d87dc895f1f4c2bc800b07ea405c3e3856d09da379c3ab42a3854636543dc42a38546365421287b4854736542ac80050ade12bc36686dd0b1e0b6c6c58f4b0e3e1eec65b82a30e9912be3d88005194236c43d644698ada15943ac444f89da1492212c02d005e15a41f5c4d508d10d261a48bdb17ca0eb42158be0869300b401783b507622f742158bd883ff00ac016802f1446287c51283ab085628820e2c4411abd00163d380050e0101660178d7e800b071401780590056001c002805b01f607fc3ce83eb025604841fa842708060d24050856d0eba0ba47a382dd0e8d0fae217843b069217221f0c4cf1b750efe0a08b0885cb043c42542a796f60a5c5c542a3805e15b4655821d8aa2100a0ffc1c51a1e10b42e841c5805e070e29d8547080506a622086b50c7a07fa0a8c56309b9047e19c8273062a3ff2087c56d04f63f5a073c85100d30ce44214049826a040c76340478c1a188c0234001800201a4083802500923c8466e83a501ce0efc2dc81511c16043c3118625023e246c7d28920821f000479080e7077e01242dc810e82a3000479080e7077e01242dc8069020e06a40a88ef700023c8402485b900d2041c66e83a50c1a047c077891d051a0a54761891682a3000479080e7077e01242dc8069020e33741d281508353000479080e7077e01242dc8069020e33741d28f4102a3249477b811f93ca1834736807e81cf12bc25b80490a3e3d04073800100d2041c0128f210892112c77d84950356071c6758425023e183c2f881510706270c79889aa82a301a44d48f311381047e31280e70002043e034810702b1039e0248001017202dc4dc40c5816e0562034cf21089633ac7908cdd074a00040248951016e2564034895b07060f9c343862b0d0a193c25784bd078e011c0ac804d020609744a3822519ee252409b80bd124d01a6034895f0a262582034cf2119ba03144a983eb00d103160248f2112a206f41df890f0046000405b8cdd074a042c73c85fd1e163c044938f37129101a61c280491e4225440de83bf121e000401c80b719ba0e940a6802f00d2249c01d8d57039625340fb86eb0256040c4de894680d33c840178cdb129e11bc487804912a233741d284b7097e112c0488f0b0452093c2fe873d0c6e017c74381cb02ba2532024cf21095e337425e8049078e01a479b80c480d301a406240d79c5a3c02062c0491f7e0002034c0691e4212bc66e84bd00920f1c28b80cf000200bc7058dcf018a24344a0893b12560e1474281bf036624d466d8932818b01a479084af19ba12f402483c70a2e0e9400080ab018a035c78585fd0c1e3c5428c897881af3b14492892112220e1407b809b055606cc0d48918818b00040558107004a3c842578cdd097a01241e38517074a112c227813b027e2444062897712de3c2c36089e51caa25a2034c4af1e42337425e8049078e14644b040498092049c063844f089238e479083bf000200bc2a6854f01ae02e4151895b1356261c01d80691a16047c7748d031366270c30980e7052a017c0e889e105ca0aac07e40d78092049c79083bf19ba0e9400080d712b6252472f8927026e043c30486030d0e18840a8804f07c23ecc1e88958821f0004790844b0bf233ac4ac40d7818e3be40248127018e113c2248e391e420efc000802f021e3cf40e280d7089e112471c8f21018e00bc79e8049024e25fc1df89870a9e14f4152844b1c16017c0e881c312fa26144c483d11dad035e06b813719d107160008107126a24b449e8931036e382c49d803907061812087c001020e00f40208659021e03546748f651ed1043e7908cdd074a00044b8892b12c60e0c0e24049818e113c2248e391e42)) (q (ReplayFast.packedGroup 6 0x27c248acb5114e205045854913956204ec59f491181562ac2487c1c9039e0a923f7c7ef19bd002607780090c2118163028712921b228c44d86d3113923fe0ad805e90f32334475859111bd1f3e06487ce90cb020c06844b1896213041e348559b321574722484b959a2afc09d8a4e90332c845b18141152107ae0f58dad049d1fbe0e584a68fa700fc3e94033806629623f3c38500151f8e77781208fbb04ec5a247d38ce200840af84a68f9f3bbc78742ad80720ab22a2c1070a891f1e1238ea0809302dc02447c3866621423ddc1091d1a03ba3dcc20d1f0506f63dc87bb037a06bc5fe47bb8f722fbc0d98c108f7306c40df81bb17e91ed65ff81af18251ec673d82d08f5b06fc7d143bf8f4e0efc09a8a5c8f4f2d3c1df8a6e8a9f281c1e889e88a5b0ec41d68aa085330f64296829918ed14b61d883ab1471138654183d1183d0bd618b81db09a214b417a444b8ada112c2c38ea485fb033417e444983be112427084c68057153c01547a189a2382204fc015013d1e762308f231dcd1e662cb8fe2877f04dc1df479397a630cc14a8aea8f1b03c46d081350276298a3c3cba1076a28523bfcb5f158a0a545a947798d4a1bc23bbc0c100bd1dc62308ea88edb1db43b88773052a2bcc1d88af48ee731141d88c408ee32f8c1d88be48edb2804517829514491d8e01f81c700bd1d760b1818c8eb72bfc09d8a648eb309146d584c6834b0294051801700ba06922a9c0010aa5095627d81e90686068c715868b00e209523abc1cd03a60a923a9c48f1fdd1d4614e81868d8b02c4024449d862a1272199c6c510820ccc421474f807e057c34c46a9837e1aa23a6c27b05411d1e19b8e348e8707241504413872237e421184128e5f07047c9406d80da023a0cec19d09223f42352c59b0d491cb65f68bdf08de2f02395c4e71a011c9e0e582e88e3f0fb413585228d5b1b4c3568db08e37047430c471991320c54433470d816606bc6b28faa8e033b4c14b862f0c220f2a14ccc83075a28f2002c0050531079600281e4850f001414346e1800a3e5a2fdc0050bf51b5e0028f888d6b00146f44699800a3d8a342c0051ac519ee0028f428ce30014792465d800a3cf232dc005193519660028cf28ca7001474b4651800a3782327c0050dad18f6002867a86bf00141af462b800a3262312c0051a09186e0028d1880430014010405f800a017a304c3ad141518163ef87d70f9616443f645f989ea3e9a03cc07907450c7667d86ad0dd105e6002831d1cba378c13e85a50ada05e41f781510aa6072c15f82ee8bd734340a3813f1615153626d854c880f13a420342e380720b8a024c0d9009117562cb86528ba3165c2f545c9866a186a2dfc59b0ca1002601c800880d30d0403445b989da332a2c8c4e90b210f2e08083ca832b06b40ca43f387e6388a226c44d1a89025e05480968b6715b46f545658ada3a9a150c56d0541158e2b68e6a8aab136465e454d89ee354a252c335094914f62b686e08a63165c7d045198682400226ec59b1f39014e0148052897f00140e889dc85c702e417144bd897a203a25bc4b7177112f63ff83170fed12de639813f157112762f28cb904e63a4c24e82f482f300147ae831d0ada046466281791a310b6677082d8895f2d0c55a813b176911a65a181411569119e09b8a5a884b03540808e888753285c5d583ad1745024e1c783dd01260f521b1ca0507622cba1adc041007a04ec1a4cb3507a22cea19ec13f027a2972197c04100762eb453783d117510c9e1b684948647060440642a58ada0a9217ec0051dfd00261c2800885cb008c34c42d186aa0e041b3422b86aa0d8a113c35b1d71069e2b7857711fd016e6328a9907a231a202cc387071631e2017c22b0452301a016ca8114fa089c54c402b800a152c6a58d248013009c7194007868613dc0f4824c800b00ac00380050e5e1db40048cab04de09ec017832f0eb90026015876d001214c419e802e801301643d3805b05de161400382e506220bf4004855d099200b42d986e30d3a0b6c3ce82fd001215742c7402d80b21e9c01682fc805f001c172831100561db4002872f03ba0bf40048a4705e900b62b58d950f1a108c3bf402b8692001e3a380590f4e016c17882fd000e00262128792800f1e74003848708a20ea43b680090a2a1424015871b0ce23dd2015c02b005a365a004c007090e19e4191875d1b32371c7a74007800e119c3b64007805e1e4c2348005000e002402d81a70f3236040d28345050603ec16941a7800a1cbc004805b08d6069c168832688d30014397800900b6160c2c281a70f320c9e3ae82dd064d119e017879307531324002872f0d920cf6002872f066a1c02017c02d005e119a168c585068a0b4217ec2fd0f410c9e0c98bbc864712dc25742fd80b2094c2ea87a683532f0c0fd8a2682a315b4662405980b21e840a882fd005600b402d81a9062207d40fc82e513f21d1c1788291143906a626b84690f3a15bc193874706521db41918c9e82a30bf40d48311067a054417283a903e20014016805b1b061e4c178816f17860a4456a44b7805a0a3c1488ad8895f00b45e6829715c50ea60d4831105ca1d1a0d4c05903521e82194c2730d2106a6194846905fa0764277859909ae05440f88005005600b40178d830e8e1e4c266816f0352286c5e2838d0752) (q (ReplayFast.packedGroup 6 0xd624c9cab70216264a55bcb8f02122b3a4fdc4931ad52766012802313f516ae42085ab10991d7644d88cb030222020b1c75d02c62762550c1cd030d2a6e45282dd10f9274e45f82dd10fd22d645a88ca88c70cdc4e9846293ff0a544ff4a958d0e0f9a447c44309d61a92442c86d110a0b7446e45818af2223a151c58105452a061f48a7d89b20f1a537c4cf103d29b620a8cc71a39223e2bd888e8bc7178c37449c18886270247bc27b0549162e2ab858a911f15bc447457d8af215f447646a18d4223da323c16d0c8e38ba535c56f1c691b9e2f386e71c4929961c98cf904e9298e2af83e094b736646aa85ac94b3168c1fa844a8f33157c3cc468983d23ffa144c4f704c63dc20f6c74719761a220b3c1ed0512059a4a0c4b30972146a2a1c54312822e72527c1b103762fda054c979015229c232cc2070a2208dc13644218cb21082523cb8f159e0a545bf4a458396061a521c8d7113a0c54435447b8fee203c18c87fa889311240ef847a8927124c02f4a1f943e29a2520cdab0a22141c78f4a3d896612e428f45439282150a51dc35719a23b724dec4d913790b5e63082d7184528e613d8cde944f0ce444c4a1b982e2a541148c029283286c4a08afe944b12d425d851e94432d445388145173d287e5a581451719286e09c813516551ffe3fd880f062a1ffa4b7ca9b165604ec5ce4901920225bc7e14543969e050c58442d38a86152c1694a1781aa363a344c3370d1128562b68ea494270324035424189a20902505c4b5049d28062b78e950b1927f62ac858c85eb32e42f282f493f3032403649f1872636cc80349eb90da0c6441249e995da30d414a8bd493c329bc0a38b0893bf12cc25c852093bb3a3c699852086471ff419187fe93b73d6c44f888502e62372281c5031ef5276626f8f7293af13d47b8496996823e7c5b84909966e2d242378b148c9f1364043864e92072bec530813b16950bee26881db05f506f60de89689203240409e813b15312406594813f14b506f60de813d026a2d9a0decafd02722ca20dcc1b91d7a06f2355c9010d56240a45ac88105ba21a244bc909116a060444b49d39a7e3c724e7cab3026e2dc24e5c26504ce017a134c26904d6017a4e1c339114d27062cc85771b9634e24dece7d0a3d1a4613985770d2126e63788d1c848313244134239818236a411c4237846e090426349b397662d0409d8ab28f871f0c4d98143028a297a4d9ca67028e2c023e1ca9d165a05045b547a786663d643e1475b877e1d6c3d3417b82f62ee216cc55105b1153600b854c93632c945cb44078b36101a4d6c0b51f010efe08683be90ab132442a49ab8196192223ac57d08e926a60d68e6292a30e2c4a8479d839a1e724d3c1ad1e711d460e587508c9f154432742e581620b9208fc55f023d19ee262867a93432ad45da813716e511de23b8bb281cf039c03483351151267e6078295178d267657c8c4d052a2faa06bce65076202d406b49838ad2374a1e0c983191a29141d68c7e848b0004124824507811e1e0858103163d0ea63c383a89307260c51d83ab1481260e1d883b518f9093625684b504991e1e4c1878693373d441a9498581a226124ccc0af015229024cbc0b901562ab24cacae515c20a3c56b4993820e2b824b8c971176526364c68bb89317262c5da498f818637224c6cb75026a2d1a4c5ca19076a2e9a3eec8490846213a3acc7dd176d1b663ac86d8931316141a5497792ee302a4c3c389070a31ea4c2cec100bd260e1d883ab142525fe6968b9892fb282409d89f092f704ec59e4979815602c44fa4977855e2cda489c91317611396272821e92e70c5c451494f95622dbc0a08b3e894b0fc4252446988d22dca498c93116a22c2c0a18b9e926324c45b5813d160124c609c8dd0922b397c095478d826e2a72117c915045e299c09d8b0088cf2f844a78af0845f04dc09a8a5e842724c45aa402f84261e342338da0805b00bc016822f183125c65b88135168125be583814714d91f763ee8ab680d701ac04745938002164a117c22f17e125b63388cde806700d401942138f1a2bf2103c213040d25a65838b9b02862d32017c02f005908561048215098d259e6668e768acb3b242b28f7e92cb12cc7004963895a3fca4afc61b12bd16562af88728b2739d41e245278b26149c2ca407580ea02924b0c82b1036060440e495f8ad2348401047e39de21f8a4aec319103d256e27e824e8627359c189882c92b321844abc3191035254e2598f9892a30e241c28c74854f0a9c5638ac9051e2b2a4a7c295187d250e4a1812a928f005c4a34039804a00a401189fc806700e4019494d9b5218624a5c05d1b0d252600c8f8680b30e0c02c41b9837206dc0df8be6843b150410e4947803604824a1c2110259250609a813d16d124f614a87ba9277022402f41b9979606e46234935926a2c3414b8b1a854f0a9c148829516f90c06180832a926b0a4414a8b0e92672e24541813b163124c65c48135163117ae2f58a9d173e04ec596492f837206cc5df492d816a02a4558492b804a3b32488c0b91221249e1c38366924b290c7cd8ab092473b6403e806315491dde01d877692433bbc047491d9c9e100a48dc91b19220e14642491b87160e0c64549198392073c14f4917922e246405a80af13d5246650a80a914d5245e05880b90156) (ReplayFast.packedGroup 6 0x57453c800b14e20104554801100ae2a941c08355016e0a342b683cb02e218440f881f90cde0624023845106ca0eb47f78517156102de01e8a5f007e29fc0ae8a79016e368a0b8c03d14be27d41e586110bfe10e4491415d83f61c0205bcaa5007a297c08080d500822aa422880278f6203a2005c311029a04cc0ae802714f2368c02b8011030e00fc53f820d008e06bc05b8a55007a297c0208aa902b22a941c0800a82b30104554803d14be11843f38aba804f00f452f810300822aa401f8a7f00ae009c0d68171154a0ab452a870102b207c430887cf05c62ac2156c03f14fe00f452f89f503f61c0452a4171807e29fc0d6803d14be040c0208aa905da0e040b889f512f207ec37583b5156905c652a803f14fe00f452f80411552015402b870103e224841d2842482bb0104554803f14fe00f452f805500ae29540ae8979016e244402382ad14f21c040f887cf02e22482156c041155200f452f800d00ae08343dc87cf02e30e942128aa482bb0a3401e8a5f14aa0f2c308866f0bfe18340128103029a0c440208aa9007e29fc00882ed055a2aec0ae8a7902e217b40d7804707c62a94168803f14fe06bc023801100ae062471c81f113ea145c49143e388c22b5a0b8c0411552015c1c08383154a2ac42308e6e82bb0a3401e8a5f14aa0f2c308862f004a040c0208aa9007e29fc02b82ed035a05740b8817505c633b44fa845115620e047968aa482af0e0c0ab43a7807a297c0208aa9157200fc53f81b105da0f8c5588383074d0f8e2158ab887670f2c52a43a7885e295453880d51222363a168c45105a10b96283865882b30a5c1e54099806e36fa04bc28d0c2e0ba41558ed480fb08644b189650891011e02382e514ba2e22023c04716322d1403e842b184901f61728b8902b2308c0238b19184217d4514807d01f6397c00e837909c101f61728b8902b2308c6108f770c42180c2fa8a2901720f8c541404785ca011a031cf0b012e026403183a7076632d403e42e5885e3092109ce671e19011e5c48adf020605640238e7082b30534172821312663cdc6108b4900e23de452e8c23169605645148627076219d41f347c785761f1a5a5c2e5029a397c4994b4987060e1c60f835718392a0e72f8a8285cb29745a48b4b1836373c07d80fd16aa007400a82c7026e2fdc3da8a83006e397c05083791452030c60f8c2107060b941d88c2296972d2471f8c1a969304e45a2cdcf16a929760838ade924b02f46d58afd1c9508ae55a8aa515620e1c1154923925a2494496892286930d2452e46b38642078c3598d23039223fc1908dfa96870a2c08a8dc2967b21ac6a48872967713dc34289cb0a410eee1f683ba962700bc17f8b2294d30c3c0928eae8d1f031c534440783b2101a2fac3b10be9173602f81d30b99190611883930d1e1902368c11307261b42245cb8314f604ec589437386e6122c689499b9b8632a4656463987aa197c31c493b891e360475e8f108617266c18541ff86720c540ff849d0dba1bb465840759bca01d210fc26909b6078c1908e1f043e073449d4b3589a216b2202c5791a020fc42024841913e0c5c41248139082204a537c4d114dd26fe4df88a8965f0c544364b2d8ada3b3a594c2370a41222e26d888a89271354249851a92cf0d2c1448e4c8db30d2c1888d6709b6098c57e86d912ce4012586c4d5161920c626884cf10610cde19b8848964b0d044244b159c3a07646524b0d83ae131a4bac9750d8d2bee3448afa96173cdc0bd498f931e05ea510cf371b9e05ea000c00114411406000850080eb000403a4b0980023ee232cc0010cb129060008a40842b000410a49f9800227e250ac001142908de0008236960f000474846d980021b62103c001040d1596000856483d700040f5406d800201b2113c001044d138e00084e2840b00041024b03800239a21e4c00107912c060008e0e80ef000403b4aff8002334a57ec0011ea919de00086768b6700042d940e38002038a15bc001056d2bee0008eb895e700046bd488b80022e12263c001098d0cee19d888a90671344267883287d715b40be83ea95e312d425d851a86fb13dc1be436b86d6062243cc87911ad2bb647788890302229a572c4d50a3d21062e08e1b1c4e2102409c8130b811f4e07f85ea84ff1f4c13f4239997e000411c4ae188fe228a481c2c7200a0d4242cc33f111121062bc8858902715bc2bc88128e1b15bc2c646df8ade390a2a0c24906a1137e19f884088c70cb4481442189de118a1acc4210dbd058e2a08162815301ec054431385e60c4a16cc54705b101be03783588047008c386400589be0012189c28d06252b666ad83e695af38e40994ad5818e2482560c76f0e960c543d142a1839a0a823a8c2170ea129a610686488f2b1e543cf84890f3528de27a8acc8aeb28dc5eb81f7183514062808574949f135426c836e9443168c66a47b5949e1ed2481ca21027e04e453347fd958204ec52a407580ea131a3fdc7fb101a0b743fe45d39206174c53481411605174e09b813514ad05560aa85d2959f34ac5c54acd8a463a042904acb8a4613cc24a4ac9837606d45e44ac78ade38ec2c742ad83660ab2562c5811eb5274e4e98866957f23bc43a82dd1111192e4bc80a9143118de31b864a956f2bdc624829517d10ef625a8d8882cb05947d84359877a))))) (q (q (q (ReplayFast.packedGroup 6 0x25dc35b8105045a066a008c5570d5e16640ab803b0016010401f8031007a015c235837308e61254484810503d61bdc0f081fb190a02bc1e787ad0bde17f43038631002207cc52d401182ae00ec0058041190a02bc01f8c0b0a46110c00881f10512269c39d872d012a38e40318a3e83e7010401f801100ae09040c488271f1607cc39641fb87a211bc60641e183c2344a0f5c4890d8607861e88c9083230cb468e86ef0d3a13b43cf8041007e15bc0c885571402121c24087948323010401f87e913fa371424384810fd906163d181571d5a1e6c3cf832d1a3a1bbc34e818502ae15dc26a8191035b121c2c5419180aa010401f80570a4626d44a0823704d906160ab8289030a1cc20c3cc4307a230f20c2c03b0016025438141718e221c146a4870a82bb25cc3944157885a055a0acc4f90fa1055e2eb878902ae1e143d58703072600ec01e8db107e21bb4684841508760efa0abc5d90f0a010401f803b007a055c3fa87df0e2e350c389811d097210ec3bd832f0fe21f5c1a4817302761dac5538f3f06ea1fb20abc7910f0a015402b8e7f0e2e047421d876f02b21b8c36e869d1942055c38a8db10e11055e0208031007600f40ab41598e2e04743b7843b1cfe1e140208031007600f438181590d9e1bb40abc15d0df21ef43ec87f30ae6055c2ab858f0b160d2419783db07ba041414d415d867234720acc717023a1dbc21d8e7f0f0a010401d815d0f7a133c0ab8e93065e0f740ac415d8e2e04743b7843b008200ec19c832f093a265c0acc54515dd055e01d8aad06b61a8a0a7c041007e13cc79f414b823a1c5a064c0c9011d03de2b686710aa50246435888305ba235203ec427083e107425c85471d550006560807d0002393418880f71e9a0cb41a8834f03be13dc45782631cbe23341278191034623ac18e8a428003000474f8ac100fb393418886d7084e175c2b5814b1312346a000c091062a0002034c4ed012a18e2000c7ff113616ec560806910860d44000814e80d30c4472687ff00d2226c2dd85a315fa22bc13184f71cee397c802823303220aa41a78fa914860c744514069865a01f403440f79c9a03dc188807d80fa354207bc0910ffe229c6b08e4d06223d34139884f119a290c37485790de207b408680f71cbe055a07bc7a3109e053c07b812d086637d20a7c699002e053a03ec5a31cbe01f41308daf1299000672683110002077c13188af1cbe353a000c3110002397c6dc81579c6e04ba000c7ff01ce02447a68e4d1f6a1ffc0008a430dd215e407b86f0800313b47268fb509b61ffc18883150e32210c521838f012a1ba449c86f10a62197c54e81d707ae10d41ba812d114613cc00040f7914e2304427838f012a03da0a7c0a50a31052e0f088af09ee397c05b40f79532171449c83af0b6d02de26d8263200a057c10d4091816621b42d188751c9a024443b84f5084e15ac2eb8d1b0b0a160c1dd86d912cd024643480b310da21d42cb88631c9a0c443ff89a31f6a1c6426780f713720f641c784ed0b46197c05b83d5107e024457e826309ee39dc802842b0e9d03de43488751c9a02cc4368fb50e32133c3ff88631346168c2cb874b062221cc0b98e2710c21bc41fa80b7107e2bf413188af09ee0e841cf8e77147a397c8028233050e0b24075c45f0aa502de321838f10c6268c2dd822503ba025480985b706a23e2c118886f127221c412b8d58816721a443a886b0ffe0e4c1f888630e8a1d2472681f10622044c75b86930d2e190c32f861f167a219c7e0883f03ba0cd427880950c8217246ff814b0bd102a668884230dcd025e5d28aa302762cca040ca27118501d6471886f05ba221a024cb9f0f1a2daa013c07503d60282005ca550102009c0058a97007a012411785eb05fe1dba024c03d14be012415580f680930e9c548805705dd009e179800b152e0e9c548803d14be015402b8945004e27d4024812514aa29c4054809702f617ac3f1841701661d7c15f8a1505e102ce07a8788812f040406a8ce501d6025c3104049809202062178ab88093299c01389f5074e2a4401e8a5f00ae29c4054822f02061b140a782ab0c460ba4306828d0765009e0058a97074e2a440208aa9007e29fc01e8a5f00aa004402b82ed024e1d440948a5514ce08bc53c8a71004a04040d6802712420e942128aa50f9e2ac44888156804f0c9410882e9008e0aac024400b80822aa401f8a7f007a297c009800b14e2020452a8027051a0f2c308866f016e056418b870114f21c740c2808d06de02ca0acc00b14e2020452a803d14be009c14683cb0c2619a409180411552015402b831b03e224841d28425154a1f3c3b786b10d120ef205bc0270ace1e8a059c4390455009e0408a55007e29fc01e8a5f01661c0453c8da300ae00440c3820d008e06bc228810101aa010455480e9004e184455286830316056455d804b08de1232059ca55074e2a4400881f1148a29e414b874a810327d41d38a9100822aa401f8a7f007a297c0088a5502ba29e405b808103162aec237872709061e6a040c03d14be00fc53f8a5502ba29e4008801300ae251414683cb0c2217fc0b8818906de07c41d28081125a02cc1dc80470a0e08120b8ca55007a297c14683cb0c221a0c01f8a7f02ba29e40208aa908a2118455d81b308de0e1424640b7807a297c01f8a7f13ea) (ReplayFast.packedGroup 6 0x26bc80a89d4809b01144c889550556111c22189c5009a03ac16089af00a2094a075c9c51dc20134022899112aa0aac22384431376034c075856902c226bc129c199036f18d43068ee905c5058615582a9127a2692075cee10805034e48581b1037e06dc4d789d5134a0b1416680ea80a306bc69789b6809b25541558043088e11142218441051a28e416089af01de182c30886330cde06640288366808b242c12989550556010c48584470882034c4ea819b136e05843358045138a10041ff804d1606269456489bb052a05d42de8cd682c305844aa40d381a625540aa89c5008a19ac0b0c61502c20b8e6e7898082c3010c73241558556242c223844308020ffc58189bb037e06644d782c5059a154a069c955008618d43068dcf1cca2602026c19b03161dc40e6801f02c205542728ee6808b1114220892708722722021c0431322041c4aa404392aa04044b580fd008625ac080895480870aac0228043009a111c222844305c624dc07d80d301ba26044aa8067021217744dd8635058206644d742e3817e3c1c07d425f802a03e209fc23d1e6504e650f8139027e2982015cdbd09b200aa062c25f0c9a0312168c5b3142a0d3a164ca0f13ea04ec50c42c389b610dc0f9851e857f098c0ef8fec85670fa45658220855f138c22681e91c5613dc1a1839d022a3fac01042ad872a0e5c2ed429d8bbe3b2a14dcdcf059d0a1e64a802e84d33f84071812c815f0fc44e040858032005404280ae84c3039c6b8881084a709ec2b68b070586337a127c2e702fe1d3207bc1711599002e00580f68487002c2e6423780161aca119c00b167508b60058492843f002c10f422b80160bf2108c00b13f508360058358840b002c4e541fb8016193a0f9c00b04d107ae005898483cb002c4b641e18016257a0d6c00b11fd05e600581788057002c015419b801612fa002c00b0009064e00581e48323002c3704187801617ea0c2c00b0d3105c6005868482bb002c33d4159801619c20abc00b0cb905560058242829f002c32d40af8016194a02fc00b0ca1015e005835e80ab002c31540418016189201fc00b0c35008600580208077002c02f4011853a04ca007c4f5098d002e00883e90f061e147a587a3001e002c660879108561c5a007c00f00223d2c3d1803b0f22108c1f487828077002c02087890af23d2c3d1810d00220f6401f803b023a350c381876f071a131425c8785067216e42e286ed012a32e439886bd1ad2093a020c42b002100f61a885ea801f1c0c00780110866003c008803b007a004e21884ae801f00ec01e870313660044006c43d1925002e3d585d70f560044020800b084e1c0c21c8a208017010427a801107d205542d08055001e003400980570746048457d888b0cf2002c01f803b068e092a020c4f500220fa40aa800d0026010433c8e3100fa0e8c445800a80c710cc0954041802200ec01e80410e0610e43ad404189ea00441f4815509f2168400680130866109c64e812d00820cac26d8afd040e1474243860500c605643e688b90f7e1cdc3ba8443099e02ba031c03b007a08bc0b8404180aa0034192808f0255002e27c800b0e261c1c387870b0dfa1bec38287090b2e13a422181d909a6108c532400b89f2055c00587ed0f961f5c0208474801713e400587b711721c843d7814f0e661344203400b899e108c005818502ba1cd43df888f00c505762218423099e166c2748a6502ba12ac3b241858b3600ec01e87c50fa21da439e80f509e202544948a648017002c39a81d90e45002e01d800b02bb1cdc6a4873e82af1f7c3ed87250f821ecc41887670e72165c0ec84aa82ab16d445e84f90b42004402a800d0026015c1f484f509ae347c0aa83a3098e12541728e58829f22e438280f50ec101063a087ed03261daa005c095001500463c2801102ae010401d803d00160414381814705662cda082cc6b07a2319a057c59d0b7e1c1438480638d263442018c1d9111d00463c2801100c604140ab803b001601045dd85c700621c4c04a80af1a1e1d02082c0310fe902be01d800b00aa010401e8057084e1f8c4a783d1166e05045b6406380221eac0ab80630f0a010401d84271775018e3c2815700ae13e451b878900c6300427c8057090e015405781050d9609b404683270789041637f87670b221da2057c03b0016010401f803d00ae0aac177818712ee0dd43cd406380ae13e451b85a10b2e00ec0058041007e0034009803d0746018c3ea87bf11721f343e88557071e133c2118df90dca1b747c5868d03ae1044280890902821c22031c4f90076002c020803d00c61ebc3db8375166e1c1404a80f50e661b2c3b04063801a004c1d184f90076002c020803d00c61f043ed8375166e05c404a80f50e721b2c3b3406389ea13e42d08d491a7634443e487eb0a52157434984e90a622c343f24011802200c60ab82528023055c01d800b065a00fc01e80570f0a347437886ef0dda1abc34e818503221e7c00887e900620f4459f8c0d055e1dac0a7849503d61fb2018c041007e00f44bb86c30ed6053c3f640118ade17943538157065a00440d685e509da166401d800b008200fc01e891b09021e5c3f084411b32132435483110062321459f8c0d07a60abc35b8769045a1cf47ee834302b900c601d800b008200fc018803d015e0f441e78b371816)) (q (ReplayFast.packedGroup 6 0x31ca255c9590849127e0a78000892707a46f2448d9b52361c30c448b8a860012242c34f09c60d4a241cf4b1e9900067a5800081673d2c05944819e962afa23dcf4b10b111d67a586a088e73d2c4e1446f9e9621e2231cf4b0d5511867a58d6088bf3d2c726445d9e961f72189cf4b062511567a5885685633d2c158444d9e963202224cf4b11c9111e7a5882c888b3d2c46044259e962222210cf4b1121105e7a5885c882b3d2c42744119e9622aa203cf4b10f510167a5883c87ff3d2c45943eb9e9623aa1f1cf4b120d0f767a5885e87ab3d2c45343d39e9623321e8cf4b11e50cae7a5832a879f3d2c43a439f9e9620da106cf4b106901567a5883a8043015455e820d061e0e7c1d0828b00410f2e7a588de877f3d2c4774285850a3e520dfc19b1a8506d60da8994836706fc0d9848a81d709ec3f740e987d213d407481d101d50eee589890080fb175c08e807c87733d2c6ae8896876715b401f8402875f3d2c4df88f281b33d2c06c43ad89ee088426c826504650e3e7a58aec86473d2c46b4069871e01a2018c4d30061070619181c0874f3c2446c413589e600ec24881348747186438b84b31e090e762f58db912610e5622184e70d490e262cc8ca1093e17da19bc337113d0e1e2ad869f0ac10e166248c43076228c21c0c33900090dee089800486ef13dc594419b887e277c0cd894086e728c462483b518750dae4ff8a2283fb05bc6598f9103f90da6570884286cf0d6c40e4365884221321afcdcf02550d6e36d800486b3074c17743559526331c6ef434981fe04c209cc2730ab61b1a09bc005143e04e45ac8137150d0cee5af8a8d026e2e4219acb5f151a050458f432f817a04ca191c3410675070626f885083132a34529829514ed057e0af81c10e5e3a8c0c4431d8bae13d42138d430e2e173c1d082ff0347068c1a5431b861e049c18343019bb602344a942fd90a2347442342e989fe142426342e789a6329a166c183007502de15082cd077a338c2d282e70cae02dc1fa8d7485cf09f466f82a1059a148c172c75705dd0b8e15b82ee859b09f42538133040a1a3a162cdab01862c0405142a184fa337c25381cb02e10a760e982a0850310dc0bd8004839f073c3a140cf819e1922129c2e7007501262318048841330243cb415389b20db46b5898307d6144c043803e806f3a6c6e6400582a6201c7a5880f100a20342ab80371022175c10480051a76200201bc803100a054c4038f4b101e20342ab8d3b100215cc2768db1080a1bbc37683750d3a1794405858f0b1613cc6ec82db090e202475a8d99058600da115c1f31ee100de23d83ef0979001627a8153100e088475a81f3040a07443fb87f904da13440ec80c7100600142788809088200da104c4f50b42203c0a988070846200426c822107d23ad40f982050336021c0e8826d1c42022c26383c50732100419383ff026604ac2c1855300160c020a9c153084e054c1fa8d43083a0e8460a85d70b0a346c5c981a38bae13142598233040a017410780a10ec6256a0a9c1531e96203a0a9c811101a15bc2ab822b1002200c0b686f10dde1a9c357869d1b26202426488951f5e20141b0835717021154405848709e612040888aff02a6068c1048e211f9108ae267880d0aae169c408856f100613b44028db11e321bbc188869d029e0c8c000827b1bde337a109c11d00a907ee1a78d3706a1075627d8d3683770dec64341b7895a282a0dacbcf17960a5c61541b195ba2b6c1148a50835f2eec45a8c4c83330da4201404b809600d20cbc123061905d662f8af5052231120b0c1bb03622fca007c5a1001d055617f822e820b041454e413583e63fd2015c4f5005503ae2eb8c0081d3175c11040d98656393401a40d586f21212069c9d70851033600c8efc816f15b415b8a38816306340ea40ab89ee02da042c28103f5019e2dd8260809b0c9404240378b362992011c0370045012e57b8291189100d601a80ab1732012c0268b271dea2b9a01ac0ab1732012c0268b2715ce00d44bf8135027a2d9462986bf008e02c450b80ab17320134593813516ca019c62e8383070e316c1ab8c56816306bc0dd81b5180a30bc3e38bd0815710bc6314067809a3cdc4bf404d98c610bc02640519e36397c098404d9b9e04b2025c0b1015628cc72f8a96808b11746e04043803e0daa012c02508562742012c043004a04ca021ce5f008a25ac0128991126e04ec4e4804b138a010c7bb86210ce601441c18154804b25540268981008a25ac01a8043088e03640128445053a019c49b80611df9013602689cd008a25ac4aa80d5139200d40218447088602d410980e9126e182c05f8ebb0c6600ec11281ab032e17cc4d7838b0ec62752026c123123d012e069844508820d9c0ba89c900962644066803b035625541c4838101d627544e386350456333c31689bb009a2692025c175139201144b5895501aa034c222844102c233a4025836682c301140b0896a82eb034c2228441124d058609a813b13023cdc49b4155888a110c1e8837681d701144b58443070e0e241c089c913aa271c06687630456333c4d789bb13522692069c66b0c2a01144b58f1512a9011602280fc80a30d5c4e3404d888e110414a8174808b2554155890b088e110c0228991009a10041ff8b03137628e406987bb052a26940db819902aa) (q (ReplayFast.packedGroup 6 0x1420c80db045615bc0c882370642078c037810d0156087c15481c100fa3abc19681e1084611743c7878b10da13bc53582e105be1bc432f88c7029201a404983db19cd078608680050ade08dc3c0877d108a22ec4338a6b05c20b7c378865f116e37fc0a485e901720e0c67341c1864208dc06d81910456106403780ab043e0aa405981e303823abc196847b03c2211223dc32103c63abc19681e108b907060f183210262028c0028191046e0bac1a981c107ee2a1c04a88b70846231a154c00501660aa403e82eb06a6070461942a9821a15bc0f18eaf065a204c2078e11099e22ea055c0ab00fa0aac190803500de07c415481f3008e03147458ad28553136c0f98da48157064403780ab000a106405980db045608dc1fb834103c313bc56340ab823208dc5a1832103c6169413188af0512387c4928f4901560784154441981b608ac2b78191046e0c8420c82831b8604340f18eaf065a18741e58445082a0e4471a86ed1a123adc191441981b608ac1e78005084a11ec80f8e26843f13dc10f82c284570efc0c880db046e22fc46e8cc11195036e06d83d080df064419085a51b86266c57e88af00de087206dc0b30456064447888e11bf2108c36e868d01b60a0c6e1810d19dd08ae11b88c2839b0fd42168419090208ac0f985230bc213cc0e684951df615a42014419885e10b42d1849f083207aa251c913059212bc1d8869b1359127e2168619097208aa0f5c22b09b62bf40f98523097636e40f54481824e119621683f50c32330c1d084b913be08ac7c142ef85e2296417741fb877a1194279811d03f5119656684f7084f04741a843b5876a1e1c5c8433d867a278206ec12d01ba3f8220ec00100690ed6085810915a10c760d78d2885bb31b4559814716810a4e1a8834f058e3d220a0cb1b16ae05045424275933e2b7212ec62904b9096e4be825b02762a7c1da8aaa84b7096c59c40f1865604ca048c2c51a6101f603a85d7005622141fa842700fa1fec20e800101fe0c72015c0750bae00ac13a89d3038e02441d6834a80eb22d47ad80f1110a120405984ed1982274c108807509922b14015852481e3120405980e9116a160427685250992133c03a8dd513a503a6188849e8167155c2ca40918ff613d40e3834701d2175c26c89dd006a0bfc04880f109c102463fd84f5038e0d1c2eb84d913ba128c2d5402b8622120404880b3052621cc2ab82dd13a6119401585ab09b213d443087fb01ea071c2eb89dd094722d404a84a288cb1204048829310c21fec07a80b310e6155c2b9831107e210242cb8f5b0a560cfc37788b5085227c4086830904de3fe44ba42dd9a761202149c0b30902157c14982371a76274a149c481063220ac16e84aa84eb120445a809104ea34ec1498464816712040598315153509d624084cf084616c436e868d04ea02421fbc8511092211c660884486ab0ce41aa41e7800214a20ccc3f7033102ae0f380aa89af175c6b6440d83a600ea173c39109de170c3768d09081a14cc29782e688fb240c1a74465967a0f3a062c10b018911861418a68804f08e4013445588aa33f2210c56f0af223521fcc57908410a9e5be8a7502762c3a14ac2a7159e293414a8935027629d21d9c7fd15a50eae72383be841300a410440418082138a1b6c32b025d0d8e40a8341105d0b361238f7c82df0f3c223816f089108a62f58dcf0091050e5ba8143168d06c632a81b105222a2c5fd8229181d0afe12d84d68017162400540cb857e032c0ab42bf887610e437a81ac84cf11841ea425b86c60ed41d58a08843707d438041938c6e096a0c1c58708f901360c9821109aa13dc0be818303be00ec1f682670a3e1e7402683b283bf056c166409d82660afc195404d813a219201fc56d1f8a136c0ef8263064a04c4026821b007e05fc48e4345898a380a0dfc439085e06fa17dc31705f509fe1a281c684d720a4438831907d5090e18f803484230db411a808b042104c613584648113136c0c9856d03e63e3c026803f202e04c4044891d048605fc7c64131929204c201fc3f707f209fc01f454384fa0c7c0bc8cf4808b148c02285208a5302cc436451d9ce603ea28cc00d0a2f273c5d945019c561052251c0fd14bd127624e86ed062a128c69e8cb089fb03fc0bd431d863a109c6a1819b08723cdc4d84493872613bc2ea857e868f0d1c0e3424d8ad224ea0e3c4930bae35dc2158205092613f42eb8d470a4228dc29181c70499124e2eb84f51a36172c00284930d7236e471b89308927175c217849288db2ed42368c7084a32e1c58b813d183106be2c285d704a2171c1a381af01fa10fc002898f131906be21c82510b0a0d1c2e385d70b06140475d853905d606ba280c15b04a20d1c2e385d70b0a160c2a48dc30a021ac41758e37035f0dfc0d74501877a345c57841ef9b860c3409881ef011d124e3e9804884a3124c2eb85830a2e13f40f480050a02094479b8d8700ba28da28bc4930bae161407f8db9000a17ac21784930b0a03fc00285d71b7217ac0928dfc8a03175c2c280ff0a9236f46d781250bd513ee61c8a91028e2c82249c5d70b0a15247148493000a03f43e144f9823a0082272c049000902de18f80b68927124c6dc830e89c306b411744df8ada23dc7b68f1089af2ce43048b30897f18041c58a94897b13d411544ad86a2) (ReplayFast.packedGroup 6 0x1d4626409d825204946498af9191e31345248b750212035a04bc03503de048c6498af9191e313452482910762219a031c27d063e0a8404b405380420024029804300c610e404bc0290359018e4f185490aa209ec168833118e5014e002800901b210bc21c828901ce12b2021c00908510086005842f00860124005800500c610ac1af822f021a018c02180970092008400284090452373c029832d0592128c48983b111321984222406380c6186425c83a104560e8a031c00b00c610ac0e640638236010c02480050012284c0358f8300ba07ec11440438b46012410f86191b7213dc246805d0182018c1f680f7046613540238e5f03d60fd404b800901b20bbc2b6844b202e100c198834f00862e7c61c8575018901a61e9844500d2105204bc049029e002c215842f000a168c08e84650c320d7c10f81550451024e024800b0856024c4a0871a812700840058421085607342178049000a121c0498229065a170437786ed0d3a17942c5882b196e061c43940938b46087c38d4081816616b203fc4f704c611f46a84063817e1232010c00b000a002403f802103220124229871f06a2028c2178228809310b4005403d9152214436488768043002c216807f0042018c0248117030e002c0028009085603ec2918daf040a00f2031c00b086a06fa024c021001610b400280491ebe08ba024c0050b4604ac72f814900910086040811d0c32020408e807f00160e84010820f12823e0c0314021823a0084196800b001210c451e82571eb60d0c4678851001220bc0ec84b9071a001404a84f1046219146a083d706e2060c1d3408180fe002c06c832b086210d40408619025e0e847c18a3c81030024417800907a2002408688f1000220cc2ab85ad0dba21dc66480091be222a203fc00911b20024478848707a215cc2c586d50d9e233c4618f5b0d5e17943698ca311da29640744053895e373c4d0400b87f6014c0a5800b030a005c21c80cb0336107c09281e50839014e21d800a8053243c3ab85228017002c0c2801700523cac03f8280805310fc2eb800b030a005c03f8005014a1d6c2138092801700a40c280170142030c21f85d71a6a397c1fd807f0b460fd40a58d431cfe28f4029836f1dce34c47b3800b0139014e1fa81e31a8612cc73f814b07f6005c05083790186029c02e8d351cbe000417880530656070c10e854d02ca0b541a740539cbe00141e08c2d18aa3164029808118a1014e12383b502c2014a014c07f000a06143ad8093023a00a47b38032805300a403f874f000a1d6c08e800113620cac10583451a8500a6002807f0eb6047404985a30ada00a401983f5056d00ce004834e8053001403f817b00fe00147a383fb06f200cc146875b023a024c0c280170bae10dc1a782ab192e3d9c0cf8f6f050a05f40bb8547092a377420d875906de0d140d98951012e3e0c0148917076a3b8a03fc185003603ea03bce210d1101b605985ae8013002413f806d000a01dc07e85d7016e09fc175807d0cc901de1a3827f0bae13d40518cbf034a029402e801901aa03da036c5d7001210bc18e4045876230a2004c009085e01142eb81c702f208141a540458012056c0224061892200ea022c5d709ea08840e38439085e1484291822d182a05e43b1853b0a8e0d2c80b80cd036d00260988009025604b42eb84f50b42011475a80591286031c195822b00da006400b84d51d060dbc10e8157054901662158522808b04c400485d709ea1684022805908563dc202cc5a1038e175c09880090256397c09685c7065615b4002804f960e08ba022c12b1286142c0e880c704da0eb40364039862a079a004c077038e04c42e384f50b42002401c89490802116c1e44039801204c4072813300ee25242158947038e171c2eb84f50b4208d403c803901a60114195856d01c60ad4068840d043a0a9201cc2070656142c2b683c8801304c4072807712920de42158dcf128e071c2e380050bae13d42d08eb51282148c28d8cd90472085435f84d50d820a342b6891706de3a0c071812100c2002445c8039009e03cc02c83e70d0219fc33689e500fe153c5028a0d140e3afc50140599096041c5824039922e00cc01c884b03c22544497892a807300e4019805907ce1a0433f860f0be227940778b7900fe279c09d89f68013245c1d482bf0206096c09d82990a5a27b44f3800913e50396098842b038e171c2eb807709ea16840938fe104d203942b6816f1d6a250411c852282df15b403b842b1b9e251c2b1816f018e074401d416f9cbe01dc09380050bae13d411080d30a4201ac26a856508be2c8c14a82a702de219c211886c8347392c1b641318bae05e407e9003000a071c2d081a30eb60d2c11f813115fa3d7a0d1c5d702f203f40028b0b087d03562c180d480ef15ac0e385c7035e161427a85a10e2e135c6a18077034508e610a832b0d6908561038215026508ae09589431f05087e25982390261078e2b6840283c32abc4bd8bae8383050c245418986fa028a0a1c43b000a050c63941798b0a34a20a4c56d01fa0b2c58341458a1a0b12098cdab13bd036e3bf89e9028a0622055ca8d186a05145af4093867a25ba037ca91187213ec0a280ff16c5003e0bc81e3064204c426d8b4300de3d140d7800500fa0bac00785d7182a03e433284330979003e6d4800e80df)))) (q (q (ReplayFast.packedGroup 6 0x794592856f1092231c71a86f1000a02540ec84ef09a2010c49f8aad194e14c41c683cd00be0f0c1ab8aa68153209426881e5164a15bc2ab88411bae13bc4244055829604840f1855702922cd4372863f09a2076c17d820104de05a42534003815204ec19280a902420c4418f80550296155c59a86dd0d1a05240ed8cc9051a001406881131526385c02f83f302de05cc1c68393072e09e413b83e90006176c54086870c16049c1ef80ed158502a602a8325062202a4415882109da330478c805f02a60902054c31f062202a42ab8b350dba32840b6889b06220d6c02a40a980aa0c7c188835b1149026e26e80f280ab0c9441281e5062223742b78557166a1b7465080a703c900de16d827b006e1454289848700ae017c2538311064a0c7c08d8d3102aa0594054809b00aa0e7c356820c8153101446a80a9107105960b288d5077e06be05488dc82cb14542898d31090e026c19183eb07961ab4269872b0de20e540ed841082ab04c40a5855719461b8c34e84df0ae615c40b2411b835e04c40aa811b0aae328c2b98e42835f112404d88d5015223f204dc5570dbe328a02bc1d30a2613fc2848153035a3bac129808b025628ec1e384b10d2a015c2254037890e00dc04d88f705b60efc0988559140213b41e9409b806e04c422884410a2614e410381cd035e0d64152854b010a087402f8eed09960ba423a81d70b8213b43bc4037806e060401b81f304f6026c18f84a68137052c24381e31b321b8c34e821b0a4d00de2ae8513090e00dc13d88f7094e0b6c18888551b320d84371869d081a1c3446a88dd1b6a385402f403783e615742b68513090e08842a8827d010a017c111809b006e0b6c14f83110952215201bc56f0aba13242548036813722b441c809b1125088e2b68487084612a422c422185ca0a9210fc4ed09ce23d210dc27b05b614f206ac5590ae6035210ac19d1f523a8c7598eac841710442038e5b0419081e2bd83f881a3044c068841283e7003c044c1f3011237d401041f3864a05c40f9817f1e5e0a7c3aa81d3058508160c6842303650226192808880f30cdc0f24009801201e2032c00900c901fe004807e807b002401e41fb80120fda0fcc009052507d6004826683df00241b141eb801212120f2c00911c1078e00483ae83c300241d341d1801209820e6c0090771071e00483308387002417e41bf8012120a0dbc0090a8106ce004838e835f002423141a9801237b20d2c0090eb9067e0048ac4832300242be418d8012276a0c3c00912c1061600487a681cf0024073418180123d6a0bec009030105ee004830882f300242264177801223b20b9c0090f5105be00487a482cb002447d416380120d4a0b0c0090699055e004835082ab0024482414b801223c20a4c009115104ee00488d8826300241e8412f801221da090c009105d047e00488b08237002447c41178012239a083c2bb1e91040e0048097108e10544288647109903de004882110d20f4c7a988ce81e7002446740ef9102095446440e5851e115a071c9b3024a25a206bc00910a103561ba84e9091211c2066c5690199034e00783d481a314dc70b40c78796031c597800f113d0336247875306ae3c5a065c8410795031e4f583ca81870ec402f40bf81d227aa053cfe9118d02960d6813280e70f5423982732022178a035c10d0a01019e7f483d280c7396c002405f80be0024461405f917201cc02f806b000a018c04980670dba3284250852b021a38ac43f40939f9a14e2039c063088a024c45d405f908a13bc035844514de207c039800500c6169445f8f531e32219c2a183110ada381c1f784d51dbe017c1714073800a018c086811d1176211470d86ed1a1222e472b8eb680d7003c0314067888a02cc2228073166a207a031c8bf00d6001444c8445014a2114277856f023e219c0338a6b0dda342465c88b900c61e8440f8325049e155c3c0877d0b760d4436884a506aa09dc13c82ad02e2182c33e80ed07be2ba2052c899088a00140358113067207fc3308867007e207a035c0211175018e43f889902e622fa01fc35d007d011e22f81191f0600141888063008e1874175807d06921992023c00500c61ad4114804700c600241a982ab026600140358dcf1d920ecc745866480f3113404b826b088613ac0398079077e0f441e584470ade0e442698b1480f301cc05989eb14de37e421186e51a2a00c4417407390ce25742224063803e002422f806300cb3aec24c80730615018e197801f88be187400f8e5f0691007e22f8065192a0464111845f03d2029418382470b3e019464a86bf014e059c00f824901d202fc26a8063098e147c77d8e5f046a01e205fc94b031d029e22f81e9014a0c1c12480090c3a0bac03e8065192a1afc08a811901d200140208e4b0446029c05f81a903f207d450e40bf831a2a8457240a7905e206c295881f104a33fc22340a588be1874175807d00ca32540028305014a2e4461a813d163d029600480e90851019622f861d05d601f40048f1b06120b347be828b01f208fc21d8065047e167c725824502c62f345908ae317fe086c023406588be187403e82eb044a28c45b187b5008e019412c409d971e30cc09e8b1c812f20fc20a8319102902467d7802080eb10847f4406389aa0242029c42f0872014c031815b0012032c04e80970506) (ReplayFast.packedGroup 6 0x1f40c2801f186630e402f80490409007e00c8039003e0df40078160803f058c146803308be007c08a84f7007201140888041047609940b38d6b031d011614680e9003200e402f80a70062148c0298046803f0a34019845f0622001400f801700fa0bac0bd8061051610d407c8818806713dc00b8019051a01f41758039008a00cc11f8523022210d47af403380720a34175807d0032005c02284f70066018421a81291d6a0e1402f4061800a0a3403e82eb01fa174a019c005006605ec0a0828b01f1011627b8005035230ac614804500c2048c6e78ace80c330ac002834914562b3c1d884351d6a017a022c4f7047e397c08880c31455005e00c828d00fa0bac01c806100ce005c35f8a3d035200cc0b181eb001e017c725801f14560114615401780ce018400c828d05d600e4037803302c617e4007823f1cbe044428f805f09aa005c0c7876c80df2454033c06100320a3403e82eb0072019c002803302c607a4546833b066a03e406f830d025201bc6208c45189628bc4cc838b0ee62b64781406f96ba28445ad8b61016a0ec425f8f0c80cf018400c828d00fa0bac01c81a90066003c033812301fe3114616806f1882312c517899907161dcc56c8f0c80df276401c828d15122a3c4f78a5714960e2c05a83b102020a5c1f38a730d023af404c8a7a80cf3edc0024061851a01f4175806f00ce0182037c06f00320a3403e82eb0072397c4de805f0ee628ba037c28d00de36bc146806f1a6a005407c81c080df01f4175806100fa0bac033c005151a30d40a380ff163d0186055800480330fa4146807d05d600e400c843900c2284c00780670862114c0b081851871019e00c83e9051a0bac03e843900c2284c007812700160fb40028d8701ba3d1a030c01907da0a3403e82eb00c210c46c380050cca01bc0d4834880c3006421b83ed000a361c27e4019887201841f4805f07da0a3403e82eb0066019c72f80a1058a051400c8a4f06e5019e002842b0675005e01c828d1dfa091c00b80b080c30a3403e82eb00c210f4219800500de3bf412f814280c30a3403e82eb0256397c09b404f811629f201cc04f007204ea027c03911aa0a3419188c509da013c468802101d23ed40338f18809f0c8c2ad816d19821bc4376805f0d4e17941088cb711a6208c2648d990622199a01cc04f0042010c002805f0072121c14680af02b601841bf846f032232242af84cf1a760784063821f0a4902be0278021000a017c01c828d00ea0fb4057855f099e34ec0f288c70af213b40638524815f0084243806108dd01d6021843e80d707ec20a404f80720a3403580d900ea16941f484d91f5a053c08e8df3000a397c094853f0a8e013a03acef3051a010c1088ea9133901ae1f480391bb637d4021819a807301ac146805f004200c42af84cf015e15e469d8075113e00e422788c6815f0084018805f029635240f24075801e133c69d89eb01021b74650807380ea231a035c4ff051a00140358131006215e47da80e915fe084c23985c10dda32e4039820a80d7001428a8513090e01ac0a5857301e602bc0f283f10b2205dc6988117088213243cc8387029208dc09040af9f6a22541b080ae80d700140ff8579090e01ac37886ef0dda1a9c357869d0bca32dc066846b0d5a243411b8820819b157c28a851309fe121c14680cd046e37d4180808d1146229444f83c51476163401586950315033665b855f105620a42c68d31104e296c1208e6080d7001403a8e1d0a5634e4035889a815f048418c88550422045a054c32b184d029e0c0828d017e255c3318004812b38ac06c409388460792044c29115d501ae0778846800300041e5406789a2208a026c1d102ae31c201bc21507d500c60988003079e0f2c0bc8037001e111c19183f100620fac026844908821334033842504aa10540ec806480cf0fc415186ef0a560012026c131077e15bc1e7855b049a161c212827107121b3480e403182620efc2ad872b015e1bc437682710d4e34242128e990892084402f8391006201ac75b4037879e0c8c1ea8273036604c41df856f0ab60fc405783eb0b0e00dc0e280cd089100de09883bf0ade1bbc033400382f2000c098808903e6111c026809303660f5401b81db08921104266806587a613b41c98ca500e901360988415009a01561a08004809b0134188832307e210ec096810d00a901360988323082a13bc68086ed1a121bc431f81f3088e01340ec81f3063e0fbc0a88095086a019472481df19c2286a04ac31f02a205a40968133021a01ec75b849b04010136098832309de34043768cb907aa0be4002403789aa01340b5803711ed022600183ca80ab04c41e9839314d900fe017843512d1000e0f980550842000c01f808900be108c67f85c1065a10ec002812d0266373c72589008113000c04a827b0fde10ec0998057811600ea02ac057012a09ec01f80050006052408980890fde015403d80a480af025401f8003001e052c2ab827b07de129c09d82db1a76017c0a9805701e6045c67080d51fa205da04ac18103e600140cf85390066071c0c385c10dda03f417a887d113a03d40218b2a807f23740f280030aae15bc04a80a90c3a00fc4128841166a1b7465080a6807f00fc04a40a98a72063204ac005012a07cc29c80a8812b07cc0018005015209ec7b582a1104a)) (q (ReplayFast.packedGroup 6 0xd0c0f48e2b007e046401c84f71d6a008434580151e6e04fc2914015800a010c25b40098092001c00b828d0062157c004832b0026108c02f82af0422296c37286a70c7e001400a801b0072007412b81110a060d846598116803b0fa40fe81168027209465b86dd194201cc0f240098062005c009861d000a00744128cb70dba3284004401d800a0094003842300be00542688cb70dca006c06b81d90135006e65b86dd19423d4c426816d108d0056090882b102a08441208ff08027005400983670241004e01880130036134414681d10079006e65b86e50c7e1a9c003842300be0fa401c84f70222095c0fe80050036084408f401b8abe09cc08982fa802732dc36e8ca1002e00e400d8225002634e41b4401b800a32dc36e8cc905f23d4c4214015806220940f2889f002732dc36e8cc900c5001e0038004801b36c4463400983ca231c5928d1c800f004c00480170072001c15e82c1001a0fa41f68015096a130c25d8e59004e0124125802d00d500560048017000e003416082bd07d2004c1468d271a6600b400d801501d201aa00dc0170012001c15e8013058200346938d33005a05c40e581ab05560a3400d80e7065630646038bd3153207c40ca80ad0325006e6998461003e11da006c013000e002400b82b905820af401c8523144a349c00689bd0092017c00e8eaf061e0c4408680310abe00e400b800905823f4400d83e1004500760038013051a002417881cb007228940068fed002e0af41608d270656117c00a400d800e004c146800905e2072c00b82bd058200e45128d2705720aac18d80bd01ce00b460c8c6f18d2301c5e9838b0176065431d868707ca147402d4007800e004c0048017001a00740178da71e6e38aa017c039051a0cac03f84531e6e397c21e812a803b003400480170c3a007403f8e5f115d007600680170c3a001c1f683e9051a18f421e80d8801b003400e80e702ae0104019401d800e0fb41f4800f0c7a10f4025400d800e34cc009828d003a003417f802f086610c44d0402f9a661462006c007001a34cc219801f886211b2006cd33001a11da00ec32b01ce055c0f88c19186603145cd843318d9001e009801700722894003802f008a007c00a84f9003901160098007005e00e4512801706223abc0738041811230ca017c039144a005c146822506fa349c0dc8ebd04ea06d423380bb065600fc4c9825d148d007e01c80130a4600c40038a25002e0a3400a801d001e0a0c18d830f137a043402f801f1d7a1e4c5318023964a079200fc0070536005a00ec0070072004c146832b01ce07c479a8c19186631bc634879315d60314279838b0e5e085c0848d4d180e28d40118b66802b3abc01940078012005c01c8013144a001c0fc8015058e06c40078f49051a040a00ac0390026148c5128009000e07e417f8015085a145a00ac039002610ec2914007802e0b1c00e815b00a2005400380a2803b007472f8132803b005417f8914802b00e4146832b036e3cd2009c017051a004c00a815b003e00bc195803f04da072455b8041087a0072020c01502b6004c00f828d005e0cac00b803f04da072455b80a3086a049406d401d8012005400f828d005e0cac196815b002e00fc136819d062210d402480a3006201b436e8ca1038603ec00e81bb01ed00be00a8013005e06d201fcf290c3900ce0738157189d007e00782630082039c026843518d9006e018855f099e35bc36e868d19de07940d38e1080330fa4288850713f1005600480fb01c2005400d8dcf0026005c1468943025a0d7c1158f3b0656022c6618a471c56027c02189ce80270a346974009851a007c697803300120064219801280330024019800d1365002601980390a4600fc01c852300660024480843505b9002600b801f006600e451280450a46055c0078009086a0062004c039003e005c0198a25008a055c08e82ff051a003c720832d1366048c4de800918bd01160838d4e8067007c1468ec91b0e00e40198523051a007c764801701460df4715832b08be011c14340339a663cdc02c80171c5600e4146845301b1007e00f801700720a3401980450a4634cc79b84530129011600f8017008a290474782d2808b005c00f80c1007206244468e8f059d00ce00f801700b20114019850f0a0a2bcc16781bd05a608f45844059886210f479b8970808b011400f80391cbe26f402c8e370255016600f801700720a341be8e2b0656117c0d18047829a2e52022c01f007201c477e8e5f1b720df400b828d01e2001c1a18ebd013a09443c98a47018a0dac09e81f7162100ce35f813f059d007e019801f051a240402080450656117c59140459202005c1a1801987760a3400c80968067007c00b828d006610d401f800b01c60b740da80411d7a3cec4d58d85128d0106007826302ad00ce00f802f036a0494234402f82b6072401d401f8072007c0178433086a148a017c0e302e9007e4d98039085a016200cc4af005e0434480832d051a08940ab800f0776047406380310632103c70c8120802f007c00c84f90086005a00cc01f00320a3403e82eb007200cc1be845f0656071c6134033803e0a3403e82eb030a00cc22f80a880670a3403e82eb003e00640c28c31007230dc1c58c33002e07c461c8435171a02e401983a5011a0f9c516867f13ca26b2019c28d05d6) (q (ReplayFast.packedGroup 6 0x7cc0034003801200041888007000608640bf80a48007001401080010622001c00182a103c6001402f800b001a06cc66081a4801b0004188800700060fb4009400380020c440048003077a3f9c003800d04fa09ec002805f030e008410282d6801b000c291800700020c4414e80090149002e06580008013001c0f9800700020c44004827b000a002c0e78ad48017001c005808300020c4400980088017001472580090006001c064808f077a01740ad80b70016055c27b81d51599002e00280c91c96002400183bd1a9e148c003827b000a0004188856d094e1e740af82d90805002603d800500be001c0c0819f0a7206cc005818d040a0034003853900110036002805f0722133c001800107e232bc35d83b7075622942f383d90de60a243a3884c80170084002c0030002001c0068539036600440468187062e003c43e88410b460e6c1fe80050016071c46d889c8023003426c83e9010e000c0008311000e2a041cc894102b20a7459681ad0022337a006c007001a001c00083111f5e03ac02b40038006001a005c3e909b20ddc0ab400180160002009c253147100060038001000701240014001800200d4003831f002600340c640139f5e049c683400b8002001c204800b001a003e2048181000e000c1f4856d04220eb40428199034a0ccc0b0802906f20acc3bb8104801b09ec00183e9005200ec027808b098225041e285930b0e0c9a005c0070812000c1214001801e002c02f80010042004c0f28ca30dba328400640138002003c2ab800b1b6a017a007c00b00be000401081ae8017017c00080210276234466088c48013220c44e817d11a90006000805f00420f2c0988007000605e401a831f064a0ac40d983d50012134c0ed80648013110422180370891001e000800b000e003c0f38863025e0014010800880170004003800f03ce218c097800507d237d4004c6db10d9001e000812f079e205c268800710e602042b786dd19423fa443440078002205c0978005079e0c440f380bf000e017c004883f0c3a198c255400980020f3c2118005025e0d0417340078002001409783cf017e205c108886f0882001c41f849301ed001e00083cf000a04bc05f88730166079c188861d095600ac434833f09da2b1a000c28d002e0024188800108be18740094001800e002414680e9001600c4063842300be16a42af80010622003c0df88a5005a226c3338d9d02d9004e0038009051a03a40058031018e108c02f83e9063216a42af8311002e00e422f859f0242025c415856f0422001441381ef1c3a1bc4353801304d63f440d0815d002a13cc2aa401580120c44003828d01d2002c01880c70846017c00b80391fa206840ae819d09b214140c1807708f1004e004828d01d2002c018848901ca38f2005c009051a03a400380390016031c211805f07d2009400985230036117a005c009051a03a41888017007204c4005801508be18740028447077e0f2c04b81d90ade387437886430cbe0064291825704620f4a00cc3d91bfe0f4a00ac009051a03a400080d28017002401c828d002a002c22f40158262002418880170c3a015420a400b88a607d2000c009062a00c4098827305e600e4146800106260efc22980250ade01ac1bd81ec8013002401c800b07d2376c25c82c30049002e00e800b000e017c00a80930261005602f801d0016001c004800f002e00e4146801f04e600642af8423099e043c04086dd002a11fc0d38381092d005600a885b0ade3ac200cc03900120074005803108a61c7c00c8022803f00740058009001e007c018801907fd007e0038009001e017c00e800b0846227a00ec0070012003c01c801d08620df400f802700be012401880150846133c0f28ff1093a210a013c00900720074218837d1bea376c018838d004e00bc06b80f303ba13c410885d1022d00be0048027001e0522013c039003a10c40048df50062007c1be800f004e210c7f884c9005b00e46b588a0804f007400484311bea00c401c837d001e074424e401f801200e400e843106fa003c0a588a504e60d9200ec009004a007400f4025811a004a00fc131000e017c211802103c90076004803908a6001c00f8013003a002401c871f08a6008a00fc00900721c7c229808d003e008e09a805f000e002400780230846009c012884c804f00844564025865215dc47440238012003c1ff83dd0d220f8a00fc009011a00e42298007003b006402f8423099e3fc478c802110a500662b780090072114c00781f508aa1bbc3768cb907aa001c004800f03ea15bc2cc8273065214d409c82f70816008420b401583ea108c03c401380720fa473e8eb480130a3400480d9001200e42d28013002a047404880191282186200dc0170506169401c801915e2006c0948196802b004c2d28009006a0054094801b803201d200ac009006a006c0098015003a2a040298cf0803b2a0402980170506007418780051b9e0e7200ec0531af20c0c272401b851a004c00a8d2f0b4a002400b80390966131425c894104063ad433b83ed019e05c4002805f1f923c9c0d5819d1dda089c01a805305da08244c583730c96042c00d82ff16ee261c673401b85060a6c187401380720024107871b001200e429183e900be001c00d84230025006e00a83d907d200140348130802b002400b828d01b2) (ReplayFast.packedGroup 0 0x700020c440028003001224640d686b48013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20708 : (runProg 6 (evenMask 217) (s20708,get4 s20708 0) p20708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h79 h96 h103 h106 h108 h110 h112 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20708 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1101,(R (R Z6745 u47 47) u74 74),Z1101,Z1101⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z7593 u110 110),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3380⟩,⟨⟨(R Z254 u14 14),(R (R (R Z5432 u32 32) u96 96) u103 103),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1271 121),(R Z6978 u110 110),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2662,(R Z7817 u64 64),Z2662,Z2662⟩,Z3691⟩,⟨⟨(R u4 Z548 4),(R Z5835 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1479,(R Z7187 u64 64),Z1479,Z1479⟩,(R u120 Z2892 120),(R (R (R Z4070 u32 32) u79 79) u96 96)⟩,⟨⟨Z903,Z6253,Z903,Z903⟩,⟨(R u4 Z1822 4),Z7409,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z3015 57),(R (R Z4423 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,Z6800,Z1127,Z1127⟩,⟨(R Z2346 u110 110),(R Z7677 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3469⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z5515 u32 32) u96 96),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1336,(R Z7012 u110 110),Z1336,Z1336⟩,(R u53 Z2728 53),Z3775⟩,⟨⟨(R Z651 u79 79),Z6002,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u78 Z1534 78),(R Z7247 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u120 Z2909 120),Z4144⟩,⟨⟨Z958,(R Z6346 u64 64),Z958,Z958⟩,⟨(R u117 Z1917 117),Z7462,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5209 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1164,(R Z6871 u47 47),Z1164,Z1164⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7720 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3538⟩,⟨⟨(R u68 Z366 68),(R (R Z5596 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1375,(R (R Z7052 u64 64) u74 74),Z1375,Z1375⟩,(R u117 Z2749 117),Z3830⟩,⟨⟨Z716,Z6094,Z716,Z716⟩,⟨Z1573,(R (R Z7287 u47 47) u110 110),Z1573,Z1573⟩,(R u121 Z2934 121),Z4248⟩,⟨⟨(R u68 Z999 68),Z6506,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1969,(R Z7500 u64 64),Z1969,Z1969⟩,(R (R Z3234 u47 47) u64 64),(R Z4524 u103 103)⟩⟩,⟨⟨⟨Z175,(R (R Z5314 u32 32) u96 96),Z175,Z175⟩,⟨Z1211,Z6921,Z1211,Z1211⟩,⟨Z2602,(R (R Z7765 u64 64) u110 110),Z2602,Z2602⟩,Z3591⟩,⟨⟨(R u65 Z428 65),(R (R Z5631 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1410,(R (R Z7124 u74 74) u110 110),Z1410,Z1410⟩,(R u117 Z2786 117),Z3875⟩,⟨⟨(R u65 Z843 65),(R (R Z6166 u64 64) u74 74),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z7351,Z1712,Z1712⟩,(R u57 Z2955 57),Z4324⟩,⟨⟨(R u117 Z1056 117),Z6666,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2052 u48 48),(R Z7553 u110 110),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3325,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z6758,Z1105,Z1105⟩,⟨Z2295,(R Z7611 u64 64),Z2295,Z2295⟩,Z3390⟩,⟨⟨(R u78 Z268 78),(R (R Z5441 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1279 121),Z6986,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2668,(R (R Z7831 u47 47) u64 64),Z2668,Z2668⟩,Z3719⟩,⟨⟨(R u4 Z560 4),(R Z5872 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1496,(R Z7199 u47 47),Z1496,Z1496⟩,(R u120 Z2896 120),(R (R Z4088 u79 79) u107 107)⟩,⟨⟨Z913,Z6286,Z913,Z913⟩,⟨(R u4 Z1834 4),(R Z7433 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R (R Z3050 u107 107) u124 124),(R (R (R Z4436 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5122 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,(R Z6828 u64 64),Z1135,Z1135⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),Z7691,(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,Z3473⟩,⟨⟨(R u4 Z335 4),(R (R Z5520 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1340 u74 74),(R Z7021 u64 64),(R Z1340 u74 74),(R Z1340 u74 74)⟩,(R u53 Z2735 53),Z3784⟩,⟨⟨(R u78 Z692 78),Z6033,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1546 78),(R Z7261 u110 110),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u57 Z2916 57),Z4172⟩,⟨⟨Z967,Z6374,Z967,Z967⟩,⟨Z1931,(R Z7471 u47 47),Z1931,Z1931⟩,Z3178,(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5239 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1175,(R (R Z6882 u47 47) u64 64),Z1175,Z1175⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7729 u64 64) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3546⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1385,(R Z7071 u74 74),Z1385,Z1385⟩,(R u53 Z2758 53),Z3841⟩,⟨⟨(R Z729 u47 47),(R Z6106 u74 74),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1597,(R Z7292 u64 64),Z1597,Z1597⟩,(R u121 Z2938 121),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),Z6545,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1975 u110 110),Z7512,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3258,(R (R Z4544 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u120 Z1221 120),Z6935,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2611,(R Z7783 u110 110),Z2611,Z2611⟩,Z3603⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z5644 u32 32) u96 96) u124 124),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1441 u76 76) u96 96),(R Z7139 u74 74),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,(R u53 Z2818 53),Z3880⟩,⟨⟨Z864,Z6182,Z864,Z864⟩,⟨(R u106 Z1743 106),(R Z7367 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u121 (R u106 Z2980 106) 121),Z4352⟩,⟨⟨(R u117 Z1064 117),Z6714,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u120 (R u112 Z2070 112) 120),(R (R Z7563 u64 64) u110 110),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,Z3339,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1116,Z6768,Z1116,Z1116⟩,⟨(R Z2319 u47 47),Z7641,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3417⟩,⟨⟨Z281,(R Z5479 u107 107),Z281,Z281⟩,⟨Z1300,(R Z6991 u64 64),Z1300,Z1300⟩,⟨(R u120 Z2699 120),(R Z7842 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3737⟩,⟨⟨Z614,Z5962,Z614,Z614⟩,⟨Z1500,(R Z7211 u110 110),Z1500,Z1500⟩,(R u120 Z2901 120),(R (R Z4112 u79 79) u124 124)⟩,⟨⟨Z917,Z6309,Z917,Z917⟩,⟨(R u53 Z1879 53),(R Z7441 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z3076 u44 44),(R (R Z4440 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,Z5130,Z88,Z88⟩,⟨Z1153,(R Z6838 u64 64),Z1153,Z1153⟩,⟨(R u112 Z2488 112),Z7699,(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3495⟩,⟨⟨(R u4 Z345 4),Z5576,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1363,(R Z7026 u64 64),Z1363,Z1363⟩,(R u117 Z2739 117),Z3791⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z6046,(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1565,(R Z7268 u110 110),Z1565,Z1565⟩,(R u57 Z2922 57),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u4 Z978 4),Z6422,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1939,(R Z7478 u64 64),Z1939,Z1939⟩,(R Z3182 u64 64),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5246 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1179,(R (R Z6897 u74 74) u110 110),Z1179,Z1179⟩,⟨Z2560,(R Z7738 u47 47),Z2560,Z2560⟩,Z3566⟩,⟨⟨Z384,(R (R (R Z5617 u32 32) u96 96) u107 107),Z384,Z384⟩,⟨Z1389,(R (R Z7079 u47 47) u74 74),Z1389,Z1389⟩,(R u53 Z2762 53),Z3860⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z6122 u74 74),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z7306 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u121 Z2944 121),(R Z4272 u103 103)⟩,⟨⟨(R u68 Z1015 68),(R Z6557 u47 47),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1984,(R Z7530 u64 64),Z1984,Z1984⟩,Z3263,(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5347 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R Z6945 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2634,(R (R Z7793 u64 64) u110 110),Z2634,Z2634⟩,Z3641⟩,⟨⟨Z493,(R (R (R Z5651 u32 32) u96 96) u124 124),Z493,Z493⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R Z7159 u74 74) u110 110),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,(R u53 Z2822 53),Z3884⟩,⟨⟨Z885,Z6206,Z885,Z885⟩,⟨Z1765,(R (R Z7392 u47 47) u110 110),Z1765,Z1765⟩,(R u57 Z3001 57),(R Z4378 u103 103)⟩,⟨⟨Z1076,Z6725,Z1076,Z1076⟩,⟨(R u57 Z2095 57),(R Z7574 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353,(R Z4724 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5077 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1123,(R Z6792 u64 64),Z1123,Z1123⟩,⟨Z2336,(R Z7656 u110 110),Z2336,Z2336⟩,Z3424⟩,⟨⟨Z303,(R (R Z5509 u32 32) u96 96),Z303,Z303⟩,⟨Z1310,(R Z7005 u110 110),Z1310,Z1310⟩,(R u53 Z2722 53),Z3743⟩,⟨⟨(R u78 Z633 78),Z5978,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1518,(R Z7237 u64 64),Z1518,Z1518⟩,(R u120 Z2905 120),Z4126⟩,⟨⟨Z941,Z6326,Z941,Z941⟩,⟨(R u117 Z1903 117),(R Z7452 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5169 u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,Z6856,Z1158,Z1158⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z7704 u64 64),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3505⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5589 u32 32) u96 96) u107 107),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1370,(R (R Z7035 u47 47) u64 64),Z1370,Z1370⟩,(R u117 Z2744 117),Z3806⟩,⟨⟨Z708,Z6065,Z708,Z708⟩,⟨Z1569,(R Z7279 u110 110),Z1569,Z1569⟩,(R u57 Z2929 57),Z4224⟩,⟨⟨(R u4 Z986 4),Z6470,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1951,(R (R Z7487 u47 47) u64 64),Z1951,Z1951⟩,(R Z3209 u110 110),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5282 u107 107) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1203 u32 32),Z6910,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2585,(R Z7751 u47 47),Z2585,Z2585⟩,Z3583⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5624 u32 32) u96 96) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R (R Z7094 u64 64) u74 74),Z1393,Z1393⟩,(R u120 (R u117 Z2782 117) 120),Z3866⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z6142 u74 74),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u65 Z1692 65),Z7344,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2948 57),Z4306⟩,⟨⟨(R u53 Z1027 53),Z6630,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2030,Z7540,Z2030,Z2030⟩,(R u120 (R u112 Z3304 112) 120),(R Z4620 u107 107)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5368 u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1254 57),(R Z6958 u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2658,Z7801,Z2658,Z2658⟩,Z3684⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5806 u107 107),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1471,(R (R (R Z7171 u47 47) u64 64) u74 74),Z1471,Z1471⟩,(R u117 Z2843 117),Z3970⟩,⟨⟨Z895,(R Z6230 u64 64),Z895,Z895⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z7398,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,(R u57 Z3011 57),Z4398⟩,⟨⟨Z1090,(R Z6734 u74 74),Z1090,Z1090⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7580,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3372,(R (R (R Z4924 u32 32) u79 79) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4980 u32 32) u79 79) u96 96) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,Z6751,Z1102,Z1102⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R Z7594 u47 47),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,Z3382⟩,⟨⟨(R u78 Z256 78),(R (R (R Z5434 u32 32) u96 96) u107 107),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u121 Z1274 121),(R Z6981 u64 64),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2663,(R Z7819 u110 110),Z2663,Z2663⟩,Z3692⟩,⟨⟨(R u4 Z551 4),Z5837,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1481,Z7191,Z1481,Z1481⟩,(R u120 Z2893 120),(R (R (R Z4072 u32 32) u79 79) u96 96)⟩,⟨⟨Z905,Z6254,Z905,Z905⟩,⟨(R u4 Z1825 4),Z7412,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z3036 121),(R (R Z4424 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5118 u32 32) u96 96) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1128,(R Z6802 u110 110),Z1128,Z1128⟩,⟨Z2356,(R (R Z7684 u64 64) u110 110),Z2356,Z2356⟩,Z3470⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z5516 u32 32) u96 96),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1337 u74 74),(R Z7013 u47 47),(R Z1337 u74 74),(R Z1337 u74 74)⟩,(R u53 Z2729 53),Z3776⟩,⟨⟨(R u78 Z680 78),Z6006,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1536 78),(R Z7253 u110 110),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u120 Z2910 120),(R Z4148 u103 103)⟩,⟨⟨Z961,Z6358,Z961,Z961⟩,⟨(R Z1919 u103 103),(R Z7464 u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5222 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1165,(R Z6873 u64 64),Z1165,Z1165⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7722 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3540⟩,⟨⟨(R u68 Z367 68),(R (R Z5597 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1377,(R Z7062 u74 74),Z1377,Z1377⟩,(R u117 Z2750 117),Z3833⟩,⟨⟨Z717,(R Z6098 u64 64),Z717,Z717⟩,⟨Z1590,(R (R Z7289 u64 64) u110 110),Z1590,Z1590⟩,(R u121 Z2935 121),Z4258⟩,⟨⟨(R u68 Z1002 68),Z6510,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1971 u110 110),Z7501,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z3235 u47 47) u64 64),(R Z4534 u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5327 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u120 Z1212 120),(R Z6928 u110 110),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2607,(R (R Z7767 u47 47) u64 64),Z2607,Z2607⟩,Z3593⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5640 u32 32) u96 96) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1415 u32 32),(R (R Z7127 u64 64) u74 74),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u117 Z2788 117),Z3876⟩,⟨⟨(R u65 Z845 65),Z6170,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u42 42),(R Z7352 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u121 Z2977 121),(R Z4326 u103 103)⟩,⟨⟨(R u117 Z1058 117),(R (R Z6708 u47 47) u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z7554 u47 47),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3327,(R Z4682 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,(R Z6760 u110 110),Z1113,Z1113⟩,⟨Z2302,(R Z7617 u64 64),Z2302,Z2302⟩,Z3412⟩,⟨⟨(R u78 Z269 78),(R (R Z5442 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1280 121),(R Z6988 u110 110),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2674,(R Z7832 u64 64),Z2674,Z2674⟩,Z3722⟩,⟨⟨(R u4 Z563 4),Z5914,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1497,(R Z7201 u64 64),Z1497,Z1497⟩,(R u120 Z2898 120),(R Z4092 u79 79)⟩,⟨⟨Z914,Z6298,Z914,Z914⟩,⟨(R u4 Z1837 4),Z7434,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R (R Z3073 u44 44) u64 64),(R (R Z4437 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,Z6829,Z1137,Z1137⟩,⟨(R u112 (R u108 Z2485 108) 112),(R Z7693 u110 110),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3475⟩,⟨⟨(R u4 Z339 4),(R Z5540 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1341,(R Z7023 u110 110),Z1341,Z1341⟩,(R u53 Z2736 53),Z3786⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z6034,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R Z1548 u96 96),(R Z7262 u47 47),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u57 Z2917 57),(R Z4178 u124 124)⟩,⟨⟨Z970,Z6378,Z970,Z970⟩,⟨Z1935,(R Z7475 u110 110),Z1935,Z1935⟩,(R Z3179 u64 64),(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5241 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1176,(R Z6890 u74 74),Z1176,Z1176⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7730 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3547⟩,⟨⟨(R u68 Z377 68),(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1386,(R Z7072 u74 74),Z1386,Z1386⟩,(R u53 Z2759 53),Z3854⟩,⟨⟨(R Z731 u47 47),(R Z6110 u74 74),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R (R Z1600 u79 79) u96 96),Z7296,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u121 Z2941 121),(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),Z6546,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1976 u110 110),(R Z7518 u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3259,(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5343 u32 32) u96 96) u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u120 Z1224 120),Z6940,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2613,(R Z7786 u64 64),Z2613,Z2613⟩,Z3613⟩,⟨⟨(R Z464 u42 42),(R (R Z5645 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z7141 u74 74) u110 110),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,(R u53 Z2819 53),Z3881⟩,⟨⟨Z869,Z6193,Z869,Z869⟩,⟨(R u106 Z1746 106),(R Z7369 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u121 Z2981 121),Z4364⟩,⟨⟨(R u117 Z1065 117),Z6716,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u112 Z2071 112),(R (R Z7565 u47 47) u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3341,(R Z4700 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5026 u79 79) u107 107) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1117,Z6785,Z1117,Z1117⟩,⟨Z2320,(R Z7642 u64 64),Z2320,Z2320⟩,Z3418⟩,⟨⟨Z290,(R Z5485 u124 124),Z290,Z290⟩,⟨Z1301,(R Z6997 u110 110),Z1301,Z1301⟩,⟨(R u120 Z2705 120),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3738⟩,⟨⟨Z615,Z5966,Z615,Z615⟩,⟨Z1505,Z7216,Z1505,Z1505⟩,(R u120 Z2902 120),(R Z4116 u79 79)⟩,⟨⟨Z935,Z6310,Z935,Z935⟩,⟨(R u53 Z1885 53),(R Z7443 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R Z3077 u44 44) u64 64),(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5137,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1155,(R Z6847 u64 64),Z1155,Z1155⟩,⟨(R u112 Z2489 112),(R Z7701 u110 110),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3498⟩,⟨⟨(R u4 Z346 4),(R Z5584 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1364,(R (R Z7031 u47 47) u110 110),Z1364,Z1364⟩,(R u117 Z2740 117),Z3797⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z6050,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1566,(R Z7269 u47 47),Z1566,Z1566⟩,(R u57 Z2926 57),Z4208⟩,⟨⟨(R u4 Z980 4),Z6426,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1940,(R (R Z7483 u47 47) u110 110),Z1940,Z1940⟩,Z3183,Z4484⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5260 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1180,(R (R Z6898 u47 47) u74 74),Z1180,Z1180⟩,⟨Z2576,(R Z7740 u64 64),Z2576,Z2576⟩,Z3570⟩,⟨⟨Z387,(R (R (R Z5619 u32 32) u96 96) u107 107),Z387,Z387⟩,⟨Z1390,(R (R Z7081 u64 64) u74 74),Z1390,Z1390⟩,(R u53 Z2763 53),Z3861⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R Z6126 u74 74),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z7317 u47 47),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u121 Z2945 121),Z4290⟩,⟨⟨(R u68 Z1016 68),(R Z6558 u47 47),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1990,(R Z7535 u110 110),Z1990,Z1990⟩,(R u120 Z3292 120),(R (R Z4610 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),Z6948,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2635,(R (R Z7795 u47 47) u64 64),Z2635,Z2635⟩,Z3642⟩,⟨⟨Z500,(R (R Z5652 u32 32) u96 96),Z500,Z500⟩,⟨Z1447,(R (R Z7160 u47 47) u74 74),Z1447,Z1447⟩,(R u120 (R u117 Z2833 117) 120),Z3885⟩,⟨⟨Z887,Z6210,Z887,Z887⟩,⟨Z1771,(R (R Z7394 u64 64) u110 110),Z1771,Z1771⟩,(R u57 Z3002 57),(R Z4386 u107 107)⟩,⟨⟨Z1081,Z6729,Z1081,Z1081⟩,⟨(R u57 Z2100 57),(R Z7575 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3355,(R Z4728 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5089 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,Z6794,Z1124,Z1124⟩,⟨(R Z2342 u110 110),(R Z7659 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3462⟩,⟨⟨Z304,(R (R (R Z5510 u32 32) u96 96) u103 103),Z304,Z304⟩,⟨Z1311,(R Z7006 u47 47),Z1311,Z1311⟩,(R u53 Z2724 53),Z3746⟩,⟨⟨(R u78 Z634 78),Z5982,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z7238,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u120 Z2906 120),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z942,(R Z6334 u110 110),Z942,Z942⟩,⟨(R u117 Z1905 117),(R Z7457 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5185,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1160,(R Z6860 u47 47),Z1160,Z1160⟩,⟨(R u112 (R u108 Z2499 108) 112),(R Z7711 u64 64),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,Z3506⟩,⟨⟨(R u4 Z353 4),(R (R Z5590 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1372,(R Z7036 u64 64),Z1372,Z1372⟩,(R u117 Z2745 117),Z3808⟩,⟨⟨Z710,Z6074,Z710,Z710⟩,⟨Z1570,(R Z7280 u47 47),Z1570,Z1570⟩,(R u121 Z2930 121),Z4232⟩,⟨⟨(R u4 Z987 4),Z6493,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,(R Z7488 u64 64),Z1954,Z1954⟩,Z3211,Z4506⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5289 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1205 u56 56),(R Z6913 u110 110),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2598,(R Z7753 u64 64),Z2598,Z2598⟩,Z3585⟩,⟨⟨(R u1 Z405 1),(R (R Z5626 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1394,(R (R Z7103 u74 74) u110 110),Z1394,Z1394⟩,(R u120 (R u117 Z2783 117) 120),Z3868⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z6146 u74 74),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u65 Z1698 65),Z7347,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2950 57),Z4314⟩,⟨⟨(R u53 Z1032 53),(R Z6642 u47 47),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2031,(R Z7542 u110 110),Z2031,Z2031⟩,Z3317,Z4632⟩⟩,⟨⟨⟨Z228,(R Z5371 u103 103),Z228,Z228⟩,⟨(R u121 Z1265 121),Z6960,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2659,(R Z7802 u64 64),Z2659,Z2659⟩,Z3686⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z5810 u107 107),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1472,Z7177,Z1472,Z1472⟩,(R u117 Z2845 117),(R Z4052 u79 79)⟩,⟨⟨Z897,Z6238,Z897,Z897⟩,⟨(R (R Z1814 u100 100) u103 103),Z7400,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u57 Z3012 57),Z4416⟩,⟨⟨Z1093,(R Z6737 u74 74),Z1093,Z1093⟩,⟨(R u121 Z2126 121),(R Z7584 u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373,(R (R (R Z4939 u32 32) u79 79) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4982 u32 32) u79 79) u96 96) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,Z6756,Z1103,Z1103⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z7596 u64 64),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3384⟩,⟨⟨(R u78 Z262 78),(R (R Z5435 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1276 121),Z6982,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2665,(R Z7822 u64 64),Z2665,Z2665⟩,Z3694⟩,⟨⟨(R u4 Z554 4),(R Z5861 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1485,Z7196,Z1485,Z1485⟩,(R u120 Z2894 120),(R Z4076 u79 79)⟩,⟨⟨Z908,Z6266,Z908,Z908⟩,⟨(R u4 Z1828 4),Z7421,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z3038 121),(R (R (R Z4428 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5119 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,(R Z6803 u47 47),Z1129,Z1129⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R Z7686 u47 47) u64 64),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,Z3471⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R (R Z5518 u32 32) u96 96) u124 124),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1338 u74 74),(R Z7015 u64 64),(R Z1338 u74 74),(R Z1338 u74 74)⟩,(R u53 Z2731 53),Z3778⟩,⟨⟨(R u78 Z681 78),Z6022,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1543 78),(R Z7254 u47 47),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u120 Z2911 120),Z4160⟩,⟨⟨Z964,Z6361,Z964,Z964⟩,⟨Z1924,(R Z7465 u47 47),Z1924,Z1924⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4465 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z5235 u32 32) u96 96),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1169,(R (R Z6878 u47 47) u110 110),Z1169,Z1169⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7727 u47 47) u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3542⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z5599 u32 32) u96 96) u103 103) u107 107),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1381,(R (R Z7065 u47 47) u74 74),Z1381,Z1381⟩,(R u117 Z2751 117),Z3835⟩,⟨⟨Z719,(R Z6100 u64 64),Z719,Z719⟩,⟨Z1592,(R Z7290 u47 47),Z1592,Z1592⟩,(R u121 Z2936 121),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),Z6537,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1972 u110 110),Z7504,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z3237 u47 47),(R Z4536 u103 103)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5329 u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u120 Z1215 120),(R Z6929 u47 47),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2608,(R Z7778 u110 110),Z2608,Z2608⟩,Z3594⟩,⟨⟨(R u65 Z431 65),(R (R Z5641 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1418,(R (R Z7133 u74 74) u110 110),Z1418,Z1418⟩,(R u117 Z2789 117),Z3877⟩,⟨⟨(R u65 Z849 65),Z6174,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R Z7361 u64 64),Z1735,Z1735⟩,(R u121 (R u106 Z2978 106) 121),(R Z4336 u107 107)⟩,⟨⟨(R u117 Z1059 117),(R Z6712 u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z7561 u47 47) u110 110),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3331,(R Z4684 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4988 u32 32) u79 79) u96 96) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,Z6762,Z1114,Z1114⟩,⟨(R Z2316 u47 47),(R Z7622 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3413⟩,⟨⟨(R u78 Z274 78),(R Z5462 u103 103),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1288,(R Z6989 u47 47),Z1288,Z1288⟩,⟨(R Z2689 u56 56),(R (R Z7837 u47 47) u110 110),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3733⟩,⟨⟨Z599,Z5954,Z599,Z599⟩,⟨Z1498,Z7204,Z1498,Z1498⟩,(R u120 Z2899 120),(R Z4098 u79 79)⟩,⟨⟨Z915,Z6302,Z915,Z915⟩,⟨Z1871,Z7435,Z1871,Z1871⟩,(R Z3074 u64 64),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5125 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1141,Z6830,Z1141,Z1141⟩,⟨(R u112 (R u108 Z2486 108) 112),(R Z7694 u47 47),(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,Z3489⟩,⟨⟨(R u4 Z340 4),(R Z5563 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1346,(R Z7024 u47 47),Z1346,Z1346⟩,(R u117 Z2737 117),Z3787⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z6038,(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1553,(R Z7264 u64 64),Z1553,Z1553⟩,(R u57 Z2918 57),Z4198⟩,⟨⟨(R u4 Z973 4),(R Z6386 u110 110),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,(R Z7476 u47 47),Z1937,Z1937⟩,(R Z3180 u64 64),(R Z4470 u103 103)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1177,(R Z6891 u74 74),Z1177,Z1177⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7731 u47 47) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3548⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1387,(R Z7076 u74 74),Z1387,Z1387⟩,(R u53 Z2760 53),Z3858⟩,⟨⟨Z758,(R Z6114 u74 74),Z758,Z758⟩,⟨(R Z1601 u96 96),(R Z7303 u110 110),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u121 Z2942 121),Z4266⟩,⟨⟨(R u68 Z1012 68),(R Z6553 u110 110),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1978,(R Z7521 u64 64),Z1978,Z1978⟩,Z3260,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5344 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1229 u96 96),(R Z6942 u110 110),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2620,(R (R Z7791 u47 47) u110 110),Z2620,Z2620⟩,Z3620⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z5646 u32 32) u96 96),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R Z1444 u76 76) u124 124),(R (R Z7142 u47 47) u74 74),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,(R u53 Z2820 53),Z3882⟩,⟨⟨Z875,Z6194,Z875,Z875⟩,⟨(R u106 Z1755 106),(R Z7382 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u121 (R u106 Z2982 106) 121),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),Z6717,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z7566 u64 64),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,Z3351,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5060 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,Z6787,Z1118,Z1118⟩,⟨(R Z2321 u47 47),(R Z7648 u110 110),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3420⟩,⟨⟨Z301,Z5486,Z301,Z301⟩,⟨Z1302,(R Z6998 u47 47),Z1302,Z1302⟩,(R (R Z2716 u100 100) u124 124),Z3739⟩,⟨⟨(R u78 Z631 78),Z5970,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1507,(R Z7226 u64 64),Z1507,Z1507⟩,(R u120 Z2903 120),(R Z4118 u79 79)⟩,⟨⟨Z938,Z6314,Z938,Z938⟩,⟨(R u53 Z1888 53),(R Z7449 u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R (R Z3078 u44 44) u64 64),(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5146 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1156,(R Z6852 u110 110),Z1156,Z1156⟩,⟨(R u112 Z2490 112),(R Z7702 u47 47),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3500⟩,⟨⟨(R u4 Z347 4),Z5586,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1365,(R (R Z7033 u64 64) u110 110),Z1365,Z1365⟩,(R u117 Z2741 117),Z3801⟩,⟨⟨Z706,Z6058,Z706,Z706⟩,⟨Z1567,(R Z7275 u47 47),Z1567,Z1567⟩,(R u57 Z2927 57),(R Z4212 u103 103)⟩,⟨⟨(R u4 Z982 4),(R Z6448 u64 64),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1942,(R (R Z7485 u64 64) u110 110),Z1942,Z1942⟩,(R Z3205 u110 110),Z4490⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5263 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1181,(R (R Z6900 u64 64) u74 74),Z1181,Z1181⟩,⟨Z2581,(R Z7745 u47 47),Z2581,Z2581⟩,Z3575⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5622 u32 32) u96 96) u107 107) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z7083 u74 74),Z1391,Z1391⟩,(R u120 (R u117 Z2780 117) 120),Z3862⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R Z6129 u74 74),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R u1 Z1663 1),(R Z7342 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2946,Z4291⟩,⟨⟨Z1018,Z6561,Z1018,Z1018⟩,⟨(R Z2001 u47 47),(R Z7536 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u112 Z3293 112),(R (R Z4612 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5350 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1248 57),Z6949,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2639,Z7797,Z2639,Z2639⟩,Z3645⟩,⟨⟨Z512,(R Z5727 u103 103),Z512,Z512⟩,⟨Z1469,(R (R (R Z7167 u47 47) u74 74) u110 110),Z1469,Z1469⟩,(R u120 (R u117 Z2834 117) 120),Z3886⟩,⟨⟨Z888,(R Z6221 u47 47),Z888,Z888⟩,⟨Z1782,(R (R Z7396 u47 47) u64 64),Z1782,Z1782⟩,(R u57 Z3003 57),(R Z4388 u107 107)⟩,⟨⟨Z1087,(R Z6730 u64 64),Z1087,Z1087⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7576,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3357,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5102 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,Z6795,Z1125,Z1125⟩,⟨(R Z2344 u110 110),(R Z7666 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3465⟩,⟨⟨Z310,(R (R (R Z5512 u32 32) u96 96) u107 107),Z310,Z310⟩,⟨Z1325,(R Z7008 u64 64),Z1325,Z1325⟩,(R u53 Z2725 53),Z3756⟩,⟨⟨(R u78 Z635 78),Z5986,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1531,(R Z7244 u110 110),Z1531,Z1531⟩,(R u120 Z2907 120),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨Z952,(R Z6338 u47 47),Z952,Z952⟩,⟨(R u117 Z1907 117),(R Z7458 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4458 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5190 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1161,(R Z6865 u110 110),Z1161,Z1161⟩,⟨(R u112 Z2500 112),(R Z7717 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3527⟩,⟨⟨(R u68 Z361 68),(R (R Z5592 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1373,(R Z7043 u74 74),Z1373,Z1373⟩,(R u117 Z2747 117),Z3809⟩,⟨⟨Z711,Z6078,Z711,Z711⟩,⟨Z1571,Z7281,Z1571,Z1571⟩,(R u121 Z2932 121),Z4236⟩,⟨⟨(R u4 Z989 4),Z6494,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1957,Z7490,Z1957,Z1957⟩,(R (R Z3232 u47 47) u64 64),Z4512⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5290,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z6914 u47 47),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2599,(R Z7758 u64 64),Z2599,Z2599⟩,Z3586⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,(R (R Z7114 u74 74) u110 110),Z1398,Z1398⟩,(R u117 Z2784 117),Z3873⟩,⟨⟨(R u1 Z814 1),(R (R Z6154 u74 74) u110 110),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z7349 u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2951 57),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R u53 Z1038 53),(R Z6652 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2034,(R Z7543 u47 47),Z2034,Z2034⟩,Z3319,(R Z4638 u124 124)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z5418 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1268 121),(R Z6967 u110 110),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2660,(R Z7805 u47 47),Z2660,Z2660⟩,Z3689⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z5825 u124 124),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1473,(R Z7184 u110 110),Z1473,Z1473⟩,(R u117 Z2847 117),(R Z4056 u79 79)⟩,⟨⟨Z899,Z6242,Z899,Z899⟩,⟨(R (R Z1815 u100 100) u107 107),Z7401,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u57 Z3013 57),(R (R Z4421 u32 32) u96 96)⟩,⟨⟨Z1097,(R Z6740 u74 74),Z1097,Z1097⟩,⟨(R u121 Z2128 121),Z7586,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375,(R (R (R Z4953 u32 32) u79 79) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1104,Z6757,Z1104,Z1104⟩,⟨(R Z2215 u47 47),(R Z7601 u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3385⟩,⟨⟨(R u78 Z263 78),(R (R Z5437 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1277 121),Z6983,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2666,(R (R Z7827 u47 47) u110 110),Z2666,Z2666⟩,Z3696⟩,⟨⟨(R u4 Z557 4),(R Z5866 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,(R Z7198 u110 110),Z1495,Z1495⟩,(R u120 Z2895 120),(R (R Z4080 u79 79) u103 103)⟩,⟨⟨Z911,Z6270,Z911,Z911⟩,⟨(R u4 Z1831 4),(R Z7430 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z3040 121),(R (R (R Z4434 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5121 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,Z6818,Z1134,Z1134⟩,⟨(R u112 Z2430 112),Z7688,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3472⟩,⟨⟨Z334,(R (R Z5519 u32 32) u96 96),Z334,Z334⟩,⟨(R Z1339 u74 74),(R Z7019 u47 47),(R Z1339 u74 74),(R Z1339 u74 74)⟩,(R u53 Z2732 53),Z3780⟩,⟨⟨(R u78 Z686 78),(R Z6030 u74 74),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1545 78),(R Z7256 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u57 Z2914 57),Z4166⟩,⟨⟨Z966,Z6362,Z966,Z966⟩,⟨Z1928,(R Z7467 u64 64),Z1928,Z1928⟩,Z3158,(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1172,(R (R Z6880 u64 64) u110 110),Z1172,Z1172⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7728 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3543⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1384,(R Z7068 u74 74),Z1384,Z1384⟩,(R u117 Z2752 117),Z3837⟩,⟨⟨Z722,(R Z6102 u74 74),Z722,Z722⟩,⟨Z1594,(R (R Z7291 u47 47) u64 64),Z1594,Z1594⟩,(R u121 Z2937 121),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u68 Z1006 68),Z6541,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1974 u110 110),(R Z7508 u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3256,(R (R Z4542 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5340 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u120 Z1218 120),(R Z6931 u64 64),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2610,(R Z7781 u64 64),Z2610,Z2610⟩,Z3596⟩,⟨⟨(R Z436 u74 74),(R (R Z5642 u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1422,(R (R Z7136 u64 64) u74 74),Z1422,Z1422⟩,(R u53 Z2817 53),Z3878⟩,⟨⟨Z859,Z6178,Z859,Z859⟩,⟨(R Z1736 u42 42),(R Z7366 u110 110),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u121 Z2979 121),Z4340⟩,⟨⟨(R u117 Z1062 117),(R Z6713 u74 74),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z7562 u110 110),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3337,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R Z6763 u64 64),Z1115,Z1115⟩,⟨(R Z2318 u47 47),(R Z7639 u110 110),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3415⟩,⟨⟨Z277,(R (R Z5478 u107 107) u124 124),Z277,Z277⟩,⟨Z1299,Z6990,Z1299,Z1299⟩,⟨(R u120 Z2693 120),(R (R Z7841 u47 47) u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3735⟩,⟨⟨Z612,(R Z5958 u74 74),Z612,Z612⟩,⟨Z1499,Z7205,Z1499,Z1499⟩,(R u120 Z2900 120),(R Z4104 u79 79)⟩,⟨⟨Z916,Z6306,Z916,Z916⟩,⟨(R u53 Z1874 53),(R Z7440 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R Z3075 u44 44) u64 64),(R (R Z4439 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5126 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R Z6836 u47 47),Z1146,Z1146⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z7696 u64 64),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3493⟩,⟨⟨(R u4 Z341 4),Z5564,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1349,Z7025,Z1349,Z1349⟩,(R u117 Z2738 117),Z3789⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z6042,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1564,Z7266,Z1564,Z1564⟩,(R u57 Z2921 57),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u4 Z976 4),Z6409,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1938,Z7477,Z1938,Z1938⟩,(R Z3181 u64 64),(R Z4472 u103 103)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5245 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1178,(R Z6895 u74 74),Z1178,Z1178⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7737 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3550⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1388,(R (R Z7078 u74 74) u110 110),Z1388,Z1388⟩,(R u53 Z2761 53),Z3859⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z6118 u74 74),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z7304 u47 47),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u121 Z2943 121),(R Z4270 u103 103)⟩,⟨⟨(R u68 Z1013 68),(R Z6554 u110 110),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1981,(R Z7527 u110 110),Z1981,Z1981⟩,Z3261,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5346 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,(R Z6943 u47 47),Z1235,Z1235⟩,⟨Z2623,(R Z7792 u110 110),Z2623,Z2623⟩,Z3637⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z5650 u32 32) u96 96) u124 124),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z7155 u47 47) u74 74),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,(R u53 Z2821 53),Z3883⟩,⟨⟨Z882,Z6198,Z882,Z882⟩,⟨(R Z1761 u100 100),(R Z7387 u64 64),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z3000 57),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u117 Z1069 117),Z6720,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,Z7567,Z2083,Z2083⟩,Z3352,(R Z4722 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5075 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,(R Z6789 u110 110),Z1119,Z1119⟩,⟨Z2334,(R Z7649 u47 47),Z2334,Z2334⟩,Z3422⟩,⟨⟨Z302,Z5508,Z302,Z302⟩,⟨Z1305,(R Z7000 u64 64),Z1305,Z1305⟩,(R u53 Z2721 53),Z3741⟩,⟨⟨(R u78 Z632 78),Z5974,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1509,(R Z7234 u110 110),Z1509,Z1509⟩,(R u120 Z2904 120),(R Z4120 u79 79)⟩,⟨⟨Z940,Z6322,Z940,Z940⟩,⟨(R u53 Z1891 53),(R Z7450 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4449 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5163 u107 107),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1157,(R Z6855 u64 64),Z1157,Z1157⟩,⟨(R u112 (R u108 Z2497 108) 112),Z7703,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,Z3501⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1368,(R Z7034 u47 47),Z1368,Z1368⟩,(R u117 Z2742 117),Z3803⟩,⟨⟨Z707,Z6061,Z707,Z707⟩,⟨Z1568,(R Z7277 u64 64),Z1568,Z1568⟩,(R u57 Z2928 57),(R Z4220 u107 107)⟩,⟨⟨(R u4 Z984 4),Z6453,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1948,(R Z7486 u47 47),Z1948,Z1948⟩,(R Z3207 u110 110),Z4496⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5266 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1182,Z6906,Z1182,Z1182⟩,⟨Z2582,(R Z7747 u64 64),Z2582,Z2582⟩,Z3577⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5623 u32 32) u96 96) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R (R Z7091 u74 74) u110 110),Z1392,Z1392⟩,(R u120 (R u117 Z2781 117) 120),Z3864⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z6130 u74 74),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u65 Z1689 65),Z7343,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2947 57),(R Z4302 u124 124)⟩,⟨⟨Z1023,Z6578,Z1023,Z1023⟩,⟨(R Z2003 u47 47),(R Z7538 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u120 (R u112 Z3298 112) 120),(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5351 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1253 57),(R Z6956 u47 47),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2649,(R Z7799 u110 110),Z2649,Z2649⟩,Z3671⟩,⟨⟨Z514,(R (R Z5750 u103 103) u124 124),Z514,Z514⟩,⟨Z1470,(R (R (R Z7169 u64 64) u74 74) u110 110),Z1470,Z1470⟩,(R u120 (R u117 Z2836 117) 120),Z3950⟩,⟨⟨Z892,Z6226,Z892,Z892⟩,⟨Z1788,(R Z7397 u64 64),Z1788,Z1788⟩,(R u57 Z3010 57),Z4390⟩,⟨⟨Z1088,(R Z6731 u74 74),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7577 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3359,(R (R (R Z4908 u32 32) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5115 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,Z6798,Z1126,Z1126⟩,⟨(R Z2345 u110 110),(R Z7672 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3467⟩,⟨⟨(R Z328 u79 79),(R (R Z5513 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1335 u74 74),Z7010,(R Z1335 u74 74),(R Z1335 u74 74)⟩,(R u53 Z2726 53),Z3763⟩,⟨⟨Z645,Z5989,Z645,Z645⟩,⟨(R u78 Z1532 78),(R Z7245 u47 47),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u120 Z2908 120),Z4142⟩,⟨⟨Z954,Z6342,Z954,Z954⟩,⟨(R u117 Z1914 117),(R Z7460 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 (R u117 Z3136 117) 121),(R (R (R Z4460 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5195 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1163,(R Z6868 u64 64),Z1163,Z1163⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z7719 u110 110),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3531⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1374,(R Z7047 u74 74),Z1374,Z1374⟩,(R u117 Z2748 117),Z3823⟩,⟨⟨Z713,(R Z6089 u47 47),Z713,Z713⟩,⟨Z1572,(R Z7282 u64 64),Z1572,Z1572⟩,(R u121 Z2933 121),(R Z4244 u124 124)⟩,⟨⟨(R u4 Z990 4),Z6497,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1963,Z7495,Z1963,Z1963⟩,(R Z3233 u64 64),(R (R Z4520 u103 103) u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),(R Z5310 u124 124),(R (R (R u68 Z174 68) u76 76) u100 100),(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z6916 u64 64),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2601,(R (R Z7763 u47 47) u110 110),Z2601,Z2601⟩,Z3589⟩,⟨⟨(R u65 Z427 65),(R (R Z5630 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1409,(R (R Z7117 u64 64) u74 74),Z1409,Z1409⟩,(R u117 Z2785 117),Z3874⟩,⟨⟨(R u65 Z840 65),(R Z6162 u74 74),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z7350 u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2953 57),(R (R Z4320 u32 32) u96 96)⟩,⟨⟨(R u117 Z1053 117),(R Z6662 u47 47),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z7551 u64 64),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,Z3323,Z4644⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z5431 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1270 121),(R Z6970 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2661,(R (R Z7812 u47 47) u110 110),Z2661,Z2661⟩,Z3690⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z5829 u124 124),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1476,(R Z7185 u47 47),Z1476,Z1476⟩,(R u120 Z2890 120),(R Z4064 u79 79)⟩,⟨⟨Z901,Z6250,Z901,Z901⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z7407 u110 110),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,(R u57 Z3014 57),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z1098,(R (R Z6744 u74 74) u110 110),Z1098,Z1098⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7587 u64 64),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3376,(R (R (R Z4966 u32 32) u79 79) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20708 ok20708)
