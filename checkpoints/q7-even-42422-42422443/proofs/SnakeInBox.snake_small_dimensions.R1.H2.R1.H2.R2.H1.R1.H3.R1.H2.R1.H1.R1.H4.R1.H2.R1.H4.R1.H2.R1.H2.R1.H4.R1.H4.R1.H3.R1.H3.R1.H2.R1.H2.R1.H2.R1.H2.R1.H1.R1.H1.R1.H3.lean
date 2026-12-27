import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s38248 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457327) (lf 972881983854805024) (lf 286725)) (node (lf 8486322024707295297670) (lf 1008926172224684122) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107521091) (lf 8412724206189379584058) (lf 6107521091) (lf 6107521091)) (node (lf 57731273498697) (lf 1022431477910601798) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1006739467) (lf 3457381) (lf 1153030368069730352) (lf 1006739467)) (node (lf 131953275027624) (lf 112162266251316) (lf 131953275027624) (lf 131953275027624)) (node (lf 123709085556937) (lf 8855446081551400173658) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523751535) (lf 6936651389728249266190) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 14630469637) (lf 1153043564893814872) (lf 1220629)) (node (lf 105015642742935) (lf 138553766936676) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1022439170734014478) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 8191075026037589147668) (lf 8121131109) (lf 8121131109))) (node (node (lf 103364831690900) (lf 1144013270459334708) (lf 103364831690900) (lf 103364831690900)) (node (lf 139650796011694) (lf 9298140896832749518900) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332690018385) (lf 1022435873675477028) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304358887615) (lf 882809990636142614) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204363) (lf 3391803) (lf 6789194542823244169252) (lf 1204363)) (node (lf 11879653541) (lf 1080987064931844192) (lf 11879653541) (lf 11879653541)) (node (lf 5167947789) (lf 8043744298613848326220) (lf 5167947789) (lf 5167947789)) (node (lf 1080992019110461608) (lf 140752387334238) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1207006482449645572) (lf 3359091) (lf 140750240546872) (lf 1207006482449645572)) (node (lf 12148170915) (lf 126456051843126) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 8486529217773582450784) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 1153006176531857422) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963870385950048390) (lf 983047) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639541) (lf 8264961095818015064110) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 1022431474555158548) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 7674692292762348781588) (lf 8121147447) (lf 8121147447))) (node (node (lf 1318945) (lf 918836587491065914) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 9372080995515052818484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345441441) (lf 104465416609840) (lf 141302345441441) (lf 141302345441441)) (node (lf 1157564759124345056) (lf 7231844337501482516506) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1105927) (lf 3227975) (lf 7969822193439333613606) (lf 1105927)) (node (lf 837765199679471754) (lf 1080990363466727526) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027415695) (lf 9371972922318135263308) (lf 14027415695) (lf 14027415695)) (node (lf 614443) (lf 7674566187574735667212) (lf 614443) (lf 614443))) (node (node (lf 2214731789) (lf 3391869) (lf 1153029269363392572) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 119860458373196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 9298240003512342544486) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014896) (lf 8191147080333092323342) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805780629) (lf 1008901982968873006) (lf 10805780629) (lf 10805780629)) (node (lf 11585104750433446215706) (lf 8855464071760653877294) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8389353549) (lf 1022439171270885398) (lf 8389353549) (lf 8389353549)) (node (lf 13872496543863466164280) (lf 6936669408524805292054) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013887651) (lf 1144016568994218042) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 8855419040162426601526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 1022431476971077688) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326217) (lf 1153029267081691162) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187975) (lf 3277145) (lf 8560118009296671146032) (lf 1187975)) (node (lf 105015105872015) (lf 1144052852877934716) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 9298167937122211463254) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941613) (lf 8560172032700990390284) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 11678048302) (lf 140752388079710) (lf 1204243)) (node (lf 9002857885867424645268) (lf 123159932829786) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1022431474018287628) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007267) (lf 8191327224318187470862) (lf 2007267) (lf 2007267))) (node (node (lf 14698373275) (lf 963869285229969460) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 8855274923874838855732) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523604055) (lf 1022418281220735008) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653501) (lf 8191075027137100775446) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1368103) (lf 1144026464464650316) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 8043699252721969889338) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 124808529952848) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211543) (lf 8191147090228696973344) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548875) (lf 3391797) (lf 7969876233336327274528) (lf 548875)) (node (lf 3825541159) (lf 1035947770123173978) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 9298167921729048674362) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227529) (lf 1044959921408114758) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403029131) (lf 3506535) (lf 1153043562209460272) (lf 10403029131)) (node (lf 1466419) (lf 125356405981236) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 8486529214475047567450) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 7674521152677973508110) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147957909) (lf 15033475168) (lf 12147957909) (lf 12147957909)) (node (lf 7010591510958326464662) (lf 138553901154406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 1022399588717477908) (lf 66526426882121) (lf 66526426882121)) (node (lf 1024117) (lf 6789194534027151147028) (lf 1024117) (lf 1024117))) (node (node (lf 2214813719) (lf 918834388602028086) (lf 2214813719) (lf 2214813719)) (node (lf 3825606689) (lf 9298167918430513791028) (lf 3825606689) (lf 3825606689)) (node (lf 6510288929) (lf 1022418281623388198) (lf 6510288929) (lf 6510288929)) (node (lf 140203773386943) (lf 7674728322658879438870) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597587) (lf 3309885) (lf 7674674287159932289060) (lf 1597587)) (node (lf 15637815465) (lf 1144037459580928096) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323589) (lf 8265123241897275113548) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992018976014504) (lf 6493893502061884063756) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 918813498284261508) (lf 3539315) (lf 1153030368606601272) (lf 918813498284261508)) (node (lf 12282388627) (lf 139650191573046) (lf 12282388627) (lf 12282388627)) (node (lf 729171) (lf 1080987063925211232) (lf 729171) (lf 729171)) (node (lf 141303419363537) (lf 855771899660337166) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825410071) (lf 16912449543) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974313) (lf 9298077843139431333934) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610245001371) (lf 140752723279892) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986798679) (lf 140750240251924) (lf 7986798679) (lf 7986798679))) (node (node (lf 794657) (lf 981886982274367546) (lf 794657) (lf 794657)) (node (lf 125907840311491) (lf 9297996782744185028662) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564909216) (lf 1130522265537675312) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195139) (lf 1153009475872096282) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3211601) (lf 1153024869840420902) (lf 581639)) (node (lf 11142328842871013457934) (lf 1135033558995271782) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16040730767) (lf 9371981929517390020684) (lf 16040730767) (lf 16040730767)) (node (lf 2056429) (lf 7674638245168773726220) (lf 2056429) (lf 2056429))) (node (node (lf 5436088337) (lf 3539325) (lf 1153040264479834172) (lf 5436088337)) (node (lf 103916265447573) (lf 131955086458956) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1022395190134030348) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818463007429755056) (lf 8191183109130111352846) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563942553) (lf 1035923580867362862) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 9298194936729743179822) (lf 105016045559963) (lf 105016045559963)) (node (lf 1024077) (lf 1022405086678351898) (lf 1024077) (lf 1024077)) (node (lf 13872496542763149099064) (lf 7674539171474529533974) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10773132748219717271556) (lf 981896878013235276) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14430036163) (lf 8412724203990356328502) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076771388835266596) (lf 1044959920468590648) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260685) (lf 1153049058291286042) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1187973) (lf 3440987) (lf 7305757426680649449520) (lf 1187973)) (node (lf 8781505959783715651726) (lf 112161863598126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716465226405969936) (lf 9298185951520720978006) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389501029) (lf 1153040261258608652) (lf 8389501029) (lf 8389501029))) (node (node (lf 3422740499) (lf 12080701492) (lf 8191291225207982391364) (lf 3422740499)) (node (lf 11437512781245968695318) (lf 14630715482) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122609976631447) (lf 1022398488803180558) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023651) (lf 5682272796012252938260) (lf 2023651) (lf 2023651))) (node (node (lf 10805797013) (lf 1008905281503756340) (lf 10805797013) (lf 10805797013)) (node (lf 139100906021045) (lf 8412634130898297126964) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321431) (lf 1022425977802244128) (lf 15101321431) (lf 15101321431)) (node (lf 1153060609606975676) (lf 6936768487716607623190) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88859811120682653817520134) (lf 1008923973335646294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 918836586618650682) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288199) (lf 138003609010270) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490079) (lf 7231952427191074488352) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 8191291205416773091360) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1135026961791287386) (lf 7046766629) (lf 7046766629)) (node (lf 1663115) (lf 9371972912422530613306) (lf 1663115) (lf 1663115)) (node (lf 108807456308923179341512744) (lf 1022439175163199568) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476787339) (lf 3457387) (lf 7969840217733447778360) (lf 11476787339)) (node (lf 3959873587) (lf 138550545711156) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 8855473103149164445786) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 5903651735997144842254) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838921751) (lf 15301927012) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 139654083887216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 1022408384810631188) (lf 123709622509769) (lf 123709622509769)) (node (lf 958517) (lf 855785094202720276) (lf 958517) (lf 958517))) (node (node (lf 6375612439) (lf 1026920779524898870) (lf 6375612439) (lf 6375612439)) (node (lf 175925618933792) (lf 1026919679140855860) (lf 175925618933792) (lf 175925618933792)) (node (lf 123710025179345) (lf 1022425978204897318) (lf 123710025179345) (lf 123710025179345)) (node (lf 9445881521099197104318) (lf 1153035863883120662) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 106501) (lf 3440961) (lf 8191201135623248773156) (lf 106501)) (node (lf 3959808043) (lf 1080989263820882020) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027697860) (lf 981896877006602316) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 893003) (lf 7231790286609372577804) (lf 893003) (lf 893003))) (node (node (lf 11745239183) (lf 3424633) (lf 8191327247407931654200) (lf 11745239183)) (node (lf 31339638579237) (lf 123157785346106) (lf 31339638579237) (lf 31339638579237)) (node (lf 679957) (lf 9372081019704308629600) (lf 679957) (lf 679957)) (node (lf 141303419347153) (lf 7969714093854136991758) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5972893717) (lf 810743599364210734) (lf 5972893717) (lf 5972893717)) (node (lf 101717040857240) (lf 8265123225404600696878) (lf 101717040857240) (lf 101717040857240)) (node (lf 1126021967331803290) (lf 1022413882503069718) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17114783959) (lf 8191327227616722354196) (lf 17114783959) (lf 17114783959))) (node (node (lf 2617548835) (lf 1026922978682372154) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 918834387595395126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827491) (lf 140752723509296) (lf 827491) (lf 827491)) (node (lf 3514795) (lf 8191147086930162090010) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 3391829) (lf 8191237165519779430438) (lf 1630343)) (node (lf 105015240155303) (lf 131950456012912) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040845455) (lf 9372081008709192351820) (lf 16040845455) (lf 16040845455)) (node (lf 1958091) (lf 8191183108030599725068) (lf 1958091) (lf 1958091))) (node (node (lf 11879456911) (lf 3441023) (lf 972885284402954308) (lf 11879456911)) (node (lf 134702591025301) (lf 119861129461846) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1022405085738827788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974947) (lf 8191201123528620867598) (lf 974947) (lf 974947))) (node (node (lf 6107127827) (lf 1135002772669693998) (lf 6107127827) (lf 6107127827)) (node (lf 9224227824150620029098) (lf 7896026217641687826484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 1022424877887946778) (lf 69825498701915) (lf 69825498701915)) (node (lf 1007675) (lf 6493974572352735019030) (lf 1007675) (lf 1007675))) (node (node (lf 125905424130211) (lf 1080976068271767557) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466154191170060422) (lf 8486529194683838267446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 124807321976892) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244303) (lf 6789149504627947126816) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253521) (lf 3342685) (lf 8560136023695180660784) (lf 1253521)) (node (lf 3288719377) (lf 125356003328046) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 1080981566367072342) (lf 14027432137) (lf 14027432137)) (node (lf 16980517101) (lf 5682263785514463297550) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013707411) (lf 12483338298) (lf 1153040265016705092) (lf 12013707411)) (node (lf 105015777091751) (lf 126458870415456) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068439) (lf 1022408384407977998) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056403) (lf 1153003977911222292) (lf 2056403) (lf 2056403))) (node (node (lf 12684845205) (lf 1035926879402246196) (lf 12684845205) (lf 12684845205)) (node (lf 105015911309487) (lf 8265105214304626065460) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202699612375) (lf 1044959918857977888) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544902529118) (lf 855785094336938006) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100617059360931) (lf 1035945571099918422) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027399365) (lf 8265105217603160948794) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394310) (lf 17181925566) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260709) (lf 8560118000500578123808) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 8560262115688654241824) (lf 1138823)) (node (lf 11342766245) (lf 1026943869269082208) (lf 11342766245) (lf 11342766245)) (node (lf 5436448843) (lf 9298239979323086733370) (lf 5436448843) (lf 5436448843)) (node (lf 132506789404841) (lf 1044959922616074328) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 882809992917844024) (lf 7453250302387237781643)) (node (lf 3959840787) (lf 117659958689846) (lf 3959840787) (lf 3959840787)) (node (lf 6107586627) (lf 9372026973210245202010) (lf 6107586627) (lf 6107586627)) (node (lf 17114718383) (lf 7231817309306648477710) (lf 17114718383) (lf 17114718383))) (node (node (lf 819738705199775878) (lf 16107217008) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 66524279136309) (lf 6715425586424339398702) (lf 66524279136309) (lf 66524279136309)) (node (lf 123159866687640) (lf 1022420479438716948) (lf 123159866687640) (lf 123159866687640)) (node (lf 2023543) (lf 8560117993903508357140) (lf 2023543) (lf 2023543))) (node (node (lf 6375563279) (lf 1135007170581987382) (lf 6375563279) (lf 6375563279)) (node (lf 13624713411) (lf 1080962874669400116) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 140752723427366) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358904033) (lf 1153049058022850582) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1155205) (lf 3547567) (lf 6789194543922755797030) (lf 1155205)) (node (lf 12550791339) (lf 125353386246244) (lf 12550791339) (lf 12550791339)) (node (lf 1062962225558880396) (lf 9298167931624653324364) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909355) (lf 6493974566855176880140) (lf 909355) (lf 909355))) (node (node (lf 1140973581) (lf 3539321) (lf 972881985733853244) (lf 1140973581)) (node (lf 31339638464533) (lf 12483231802) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973254165) (lf 9372026978707803340900) (lf 5973254165) (lf 5973254165)) (node (lf 141303419314353) (lf 1153012773601722382) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268893333) (lf 837765197262700590) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 9298140893534214635566) (lf 1531963) (lf 1531963)) (node (lf 6510305357) (lf 1022425977131155478) (lf 6510305357) (lf 6510305357)) (node (lf 16577650871) (lf 1153049057888632852) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476967587) (lf 102263642062906) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 9298122883533751631926) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892579) (lf 104465953480760) (lf 1892579) (lf 1892579)) (node (lf 3211529) (lf 1153022670011826202) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335897) (lf 3490135) (lf 7231952435987167510576) (lf 335897)) (node (lf 131403519221903) (lf 138547525812344) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159822) (lf 9298140915524447191126) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056395) (lf 882809989965053964) (lf 2056395) (lf 2056395))) (node (node (lf 14026940557) (lf 1089543) (lf 140751448555600) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 131955757547606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 1022418279878557708) (lf 119311441748119) (lf 119311441748119)) (node (lf 679987) (lf 140750240202766) (lf 679987) (lf 679987))) (node (node (lf 12550627475) (lf 837768495663366196) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 9297978767246163886132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523620447) (lf 140754333941786) (lf 8523620447) (lf 8523620447)) (node (lf 2056379) (lf 7231844335302459260950) (lf 2056379) (lf 2056379))) (node (node (lf 1026913085091496068) (lf 112159246712908) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286983) (lf 9298239977124063477814) (lf 5973286983) (lf 5973286983)) (node (lf 8707908163813707907236) (lf 1044959920737026108) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277077) (lf 6936768493214165762080) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646745) (lf 3514795) (lf 999903582692818992) (lf 1646745)) (node (lf 11216124826914795094032) (lf 138550143057966) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16174948553) (lf 1144031961552978006) (lf 16174948553) (lf 16174948553)) (node (lf 16980484301) (lf 5682272792713718054926) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161207443) (lf 13690830855) (lf 8191327260602071187536) (lf 14161207443)) (node (lf 135802102669479) (lf 139653010145376) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1022424877082640398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1728691) (lf 6493974571253223391252) (lf 1728691) (lf 1728691))) (node (node (lf 12684894349) (lf 98964099989511) (lf 12684894349) (lf 12684894349)) (node (lf 105015844192430) (lf 8412697181293080428596) (lf 105015844192430) (lf 105015844192430)) (node (lf 1843297) (lf 1022418281489170468) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 1153022669743390742) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6715398561535624495238) (lf 1135024762768031830) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638077641) (lf 8265123232001670463546) (lf 15638077641) (lf 15638077641)) (node (lf 9076870067985174806694) (lf 1022439174357893188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211559) (lf 7969840204539308245024) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3309873) (lf 999903581619077152) (lf 155655)) (node (lf 1384489) (lf 1008926172358901850) (lf 1384489) (lf 1384489)) (node (lf 6107521035) (lf 8486511182484352008250) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642343) (lf 1022435875957178438) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812045835) (lf 3359079) (lf 1153035865627951152) (lf 1812045835)) (node (lf 131953275027600) (lf 117659824472116) (lf 131953275027600) (lf 131953275027600)) (node (lf 132505178579145) (lf 1008926171352268890) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584210991) (lf 855766402102116366) (lf 7584210991) (lf 7584210991))) (node (node (lf 3556974613) (lf 14630821978) (lf 1153049062854688862) (lf 3556974613)) (node (lf 135802505322663) (lf 139653278580836) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288983) (lf 1044959917650018318) (lf 6510288983) (lf 6510288983)) (node (lf 991349) (lf 1153009475469443092) (lf 991349) (lf 991349))) (node (node (lf 103364831690892) (lf 837769595174993974) (lf 103364831690892) (lf 103364831690892)) (node (lf 4094107697) (lf 9371927873127721943092) (lf 4094107697) (lf 4094107697)) (node (lf 53332690018337) (lf 1130522264732368932) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304358756543) (lf 936853186164686870) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335435) (lf 3440955) (lf 6936768495413189017636) (lf 1335435)) (node (lf 12416524453) (lf 123154228772960) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082885) (lf 8486466156383682871372) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 140753058463843) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1207006482650996740) (lf 3391859) (lf 7969876246530466807864) (lf 1207006482650996740)) (node (lf 12148170899) (lf 131953610063926) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 8855464099248444571744) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992432) (lf 6493974567954688507918) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253401) (lf 1106040) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 9297978763947629002798) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 1022435872601735188) (lf 6376087579) (lf 6376087579)) (node (lf 8523800679) (lf 7969840197942238478356) (lf 8523800679) (lf 8523800679))) (node (node (lf 270361) (lf 918836587625283642) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 8043618185729653817398) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 1022424879364341808) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304291786976) (lf 7305631313796454940698) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 122887) (lf 3260743) (lf 8191183122324250886182) (lf 122887)) (node (lf 1433647) (lf 126452897874022) (lf 1433647) (lf 1433647)) (node (lf 14966988999) (lf 8855473095452583051340) (lf 14966988999) (lf 14966988999)) (node (lf 109412288176133264657432618) (lf 7969714092754625363980) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473613) (lf 3416479) (lf 1153030368875036732) (lf 3288473613)) (node (lf 101716973740197) (lf 123158993305676) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587159) (lf 1135033558257041510) (lf 48934106587159) (lf 48934106587159)) (node (lf 8892402629997261095088) (lf 1153018271159943182) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393365) (lf 1008901983103090734) (lf 12416393365) (lf 12416393365)) (node (lf 94905178115550791936065562) (lf 1026916380605972526) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 794701) (lf 1044959918186889238) (lf 794701) (lf 794701)) (node (lf 13872496543863466033208) (lf 855768601662275606) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8338730055520019054755) (lf 963882479369502796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504451858438) (lf 981884782378696758) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 107598678076773038304280644) (lf 972878681226281016) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178765) (lf 1153035864151556122) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253511) (lf 3342681) (lf 1153022671488221232) (lf 1253511)) (node (lf 131404458745999) (lf 98967723868206) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192721) (lf 9371954913417183887446) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194661) (lf 1153029266142167052) (lf 7584194661) (lf 7584194661))) (node (node (lf 1543675923) (lf 12080021509) (lf 140753059168360) (lf 1543675923)) (node (lf 1499191) (lf 125358956118106) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1022435872064864268) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007251) (lf 1153040261392826382) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868947) (lf 963869285364187188) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107765) (lf 9297996781644673400884) (lf 8389107765) (lf 8389107765)) (node (lf 123710025195735) (lf 1022420480244023328) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664527037) (lf 1153009475603660822) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 56628540203047) (lf 1144026464598868044) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 8265060181606887161914) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798918) (lf 118760007295064) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277079) (lf 1153018272367902752) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 1153029267484344352) (lf 286739)) (node (lf 7046766631) (lf 1080983766396960858) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 9371954898024021098554) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227497) (lf 140752723689542) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476770955) (lf 3260777) (lf 1153049059767681072) (lf 11476770955)) (node (lf 3691421747) (lf 126455917625396) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353737) (lf 8855464095949909688410) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 7969669057857863204878) (lf 17114734831) (lf 17114734831))) (node (node (lf 810731505810817156) (lf 15033491552) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925158) (lf 139653412798566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967257) (lf 1022405086275698708) (lf 8120967257) (lf 8120967257)) (node (lf 8389566517) (lf 6936768486617095995412) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214813711) (lf 963870384741597238) (lf 2214813711) (lf 2214813711)) (node (lf 175925887434800) (lf 9371954894725486215220) (lf 175925887434800) (lf 175925887434800)) (node (lf 6510223393) (lf 1022420480646676518) (lf 6510223393) (lf 6510223393)) (node (lf 9445881521099734106334) (lf 7969876227838769135638) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597603) (lf 3350935) (lf 8560118002699601379364) (lf 1597603)) (node (lf 15637881001) (lf 1144037459715145824) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 8412697194487219961932) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 1152999579327774732) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 3252619) (lf 7969930289725995352120) (lf 1171471)) (node (lf 12550824099) (lf 112162668904506) (lf 12550824099) (lf 12550824099)) (node (lf 5973368901) (lf 9298240000213807661152) (lf 5973368901) (lf 5973368901)) (node (lf 132507191877809) (lf 7231844330904412749838) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972893719) (lf 16912539772) (lf 5972893719) (lf 5972893719)) (node (lf 101717107974297) (lf 8043744282121173909550) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410684874907) (lf 140754333892628) (lf 120410684874907) (lf 120410684874907)) (node (lf 7986798647) (lf 8191237155624174780436) (lf 7986798647) (lf 7986798647))) (node (node (lf 15100813465) (lf 1008908580038639674) (lf 15100813465) (lf 15100813465)) (node (lf 125907840344261) (lf 8265060179407863906358) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564843680) (lf 999895880944042032) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227907) (lf 6789194537325686030362) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1171591) (lf 3244369) (lf 936853187238428710) (lf 1171591)) (node (lf 97318524510375) (lf 1144040758115811430) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966939847) (lf 1080976068808933452) (lf 14966939847) (lf 14966939847)) (node (lf 1941707) (lf 1153018271025725452) (lf 1941707) (lf 1941707))) (node (node (lf 5436219409) (lf 3359103) (lf 1153043563014766652) (lf 5436219409)) (node (lf 134702859493557) (lf 13691191372) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641470487) (lf 1022398488668962828) (lf 52232641470487) (lf 52232641470487)) (node (lf 974965) (lf 8560117990604973473806) (lf 974965) (lf 974965))) (node (node (lf 14564139161) (lf 1080959577141149742) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276715) (lf 9298239972726016966702) (lf 105015911276715) (lf 105015911276715)) (node (lf 1567320846489043020) (lf 1022413882771505178) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 1024123) (lf 8191048005539336503318) (lf 1024123) (lf 1024123))) (node (node (lf 10773348921001831055364) (lf 1008918475777507404) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503777987) (lf 8855446061760190873654) (lf 15503777987) (lf 15503777987)) (node (lf 130307766132933) (lf 140749837197368) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293453) (lf 6493992592248802672672) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1253509) (lf 3490139) (lf 7674692308155511570480) (lf 1253509)) (node (lf 8781505959233624260750) (lf 117659421818926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078755344) (lf 9371972927815693402198) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7315693645) (lf 1153043559793541132) (lf 7315693645) (lf 7315693645))) (node (node (lf 3422773267) (lf 12214902838) (lf 1153035866970128452) (lf 3422773267)) (node (lf 11437512781245968597014) (lf 138553095848026) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 118211661586583) (lf 1022399588314824718) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635))) (node (node (lf 10805797005) (lf 1008905281637974068) (lf 10805797005) (lf 10805797005)) (node (lf 16980091067) (lf 8855355988668131672116) (lf 16980091067) (lf 16980091067)) (node (lf 140202833862871) (lf 1022431475360464928) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153060609606910140) (lf 855780696290361366) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88859811120685952419553286) (lf 1026938371710943318) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399367) (lf 9298077849736501100602) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288167) (lf 127558584090728) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178789) (lf 7674674284960909033504) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 8560226086891635212320) (lf 1138821)) (node (lf 3825606697) (lf 1135026961925505114) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 1035930176930496570) (lf 14698504387) (lf 14698504387)) (node (lf 108807751456828358694338600) (lf 1044959922079203408) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624270987) (lf 3539307) (lf 8191201146618365050936) (lf 13624270987)) (node (lf 3691405347) (lf 139650057355316) (lf 3691405347) (lf 3691405347)) (node (lf 712787) (lf 1035947769116541018) (lf 712787) (lf 712787)) (node (lf 1958119) (lf 6493947546356924235790) (lf 1958119) (lf 1958119))) (node (node (lf 84023517546404981246148614) (lf 15436128358) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 16912449656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 1022413882368851988) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980549861) (lf 7231952420594004721684) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375612431) (lf 1080963975053443126) (lf 6375612431) (lf 6375612431)) (node (lf 1597507) (lf 9371972909123995729972) (lf 1597507) (lf 1597507)) (node (lf 141302345490649) (lf 1022435873809694758) (lf 141302345490649) (lf 141302345490649)) (node (lf 9408965512754617893054) (lf 8191327228716233981974) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 172037) (lf 3473729) (lf 1153024869706203172) (lf 172037)) (node (lf 3959775267) (lf 1080989263955099748) (lf 3959775267) (lf 3959775267)) (node (lf 936861435992506508) (lf 9298140910026889052236) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 892971) (lf 8191020978444014092300) (lf 892971) (lf 892971))) (node (node (lf 11745222795) (lf 3449251) (lf 1153040264211398712) (lf 11745222795)) (node (lf 33538661834789) (lf 125356808634426) (lf 33538661834789) (lf 33538661834789)) (node (lf 5570600981) (lf 9298194966416557129828) (lf 5570600981) (lf 5570600981)) (node (lf 141303419347121) (lf 8191075022739054264334) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3825475609) (lf 819750798618968110) (lf 3825475609) (lf 3825475609)) (node (lf 833265998702641304) (lf 8412697177994545545262) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126020317460381850) (lf 1022418280549646358) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17114783927) (lf 8560262109091584475156) (lf 17114783927) (lf 17114783927))) (node (node (lf 3422855203) (lf 1080966174076698682) (lf 3422855203) (lf 3422855203)) (node (lf 1026932878448541828) (lf 9298077847537477845046) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843875) (lf 140754334122032) (lf 843875) (lf 843875)) (node (lf 3547567) (lf 1153018271965249562) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204817) (lf 3424597) (lf 1153049059096592422) (lf 204817)) (node (lf 97318524477583) (lf 1135039056419192944) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065159878) (lf 8265123247394833252438) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958059) (lf 8560117989505461846028) (lf 1958059) (lf 1958059))) (node (node (lf 14026940559) (lf 3473791) (lf 999906882167226436) (lf 14026940559)) (node (lf 103915996881045) (lf 123159664394326) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511405016791359471638) (lf 1022407284762116108) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974931) (lf 1153024868229808142) (lf 974931) (lf 974931))) (node (node (lf 3959644171) (lf 1144009971790233646) (lf 3959644171) (lf 3959644171)) (node (lf 9224227824150620029082) (lf 8043600170231632674868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338139) (lf 1022431474957811738) (lf 6510338139) (lf 6510338139)) (node (lf 2072827) (lf 6789122477532624715798) (lf 2072827) (lf 2072827))) (node (node (lf 125906229436579) (lf 1080976069681348684) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1026920778652483638) (lf 1646665) (lf 1646665)) (node (lf 134705543946405) (lf 1022424880169648188) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178773) (lf 855775199403229216) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384593) (lf 3318163) (lf 1153024870511509552) (lf 1384593)) (node (lf 7583703087) (lf 126455514972206) (lf 7583703087) (lf 7583703087)) (node (lf 15101206733) (lf 9298239994716249522262) (lf 15101206733) (lf 15101206733)) (node (lf 16175177933) (lf 5903624714399380570126) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161191059) (lf 12483354682) (lf 1153043563551637572) (lf 14161191059)) (node (lf 105015777091735) (lf 131956428636256) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 1022413881966198798) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056371) (lf 5903651739295679725588) (lf 2056371) (lf 2056371))) (node (node (lf 12684845197) (lf 1080962875541815348) (lf 12684845197) (lf 12684845197)) (node (lf 140200551866551) (lf 963869284357554228) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587355) (lf 140752723378208) (lf 17114587355) (lf 17114587355)) (node (lf 1720444884832141422) (lf 7969822184643240591382) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 127005338427555) (lf 1080981567373705302) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 8855401027962940342330) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 1022425980218163268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 1153022670414479392) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 1153040262600785952) (lf 1204359)) (node (lf 11879653543) (lf 1026943869403299936) (lf 11879653543) (lf 11879653543)) (node (lf 5436448837) (lf 9372026955618059157562) (lf 5436448837) (lf 5436448837)) (node (lf 132506789388489) (lf 140751984681048) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3441009) (lf 936853188446388280) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 119858981978166) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6107586579) (lf 1135026961187274842) (lf 6107586579) (lf 6107586579)) (node (lf 1958063) (lf 7305604285601620901902) (lf 1958063) (lf 1958063))) (node (node (lf 963853893275631750) (lf 16107233392) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655833) (lf 8043591159733843034158) (lf 3825655833) (lf 3825655833)) (node (lf 119311374549144) (lf 1130506870495608852) (lf 119311374549144) (lf 119311374549144)) (node (lf 8523817079) (lf 1153022669609173012) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375530511) (lf 1135007170716205110) (lf 6375530511) (lf 6375530511)) (node (lf 14161584323) (lf 9372026952319524274228) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490593) (lf 1022418282294476848) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224686305) (lf 6493974574551758274586) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1220741) (lf 3227973) (lf 6936768496512700645414) (lf 1220741)) (node (lf 11745452171) (lf 1135032459349426276) (lf 11745452171) (lf 11745452171)) (node (lf 1062963875027648652) (lf 8486529206778466173004) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811083) (lf 6789122472035066576908) (lf 811083) (lf 811083))) (node (node (lf 2214731791) (lf 3187075) (lf 999903583498125372) (lf 2214731791)) (node (lf 33538661720085) (lf 138550948364346) (lf 33538661720085) (lf 33538661720085)) (node (lf 565269) (lf 1135032458745413732) (lf 565269) (lf 565269)) (node (lf 132506789224625) (lf 6789194530728616263694) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805780631) (lf 918829990421299246) (lf 10805780631) (lf 10805780631)) (node (lf 32439015923739) (lf 8412724199592309817390) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389402715) (lf 1022431474689376278) (lf 8389402715) (lf 8389402715)) (node (lf 66528440295513) (lf 5903651740395191353366) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013838499) (lf 1135009369605242938) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 8265123229802647207990) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859779) (lf 124807321944120) (lf 1859779) (lf 1859779)) (node (lf 3227913) (lf 1153024869035114522) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598041) (lf 3539287) (lf 7674674293757002055728) (lf 598041)) (node (lf 105015105904807) (lf 139646903238776) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071978771065127054) (lf 9371927891819419615318) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056363) (lf 140750240186380) (lf 2056363) (lf 2056363))) (node (node (lf 11879587985) (lf 112159246352389) (lf 999917877283504216) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 14362280022) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 1022420478901846028) (lf 122610110881991) (lf 122610110881991)) (node (lf 111830139851395718072385586) (lf 1153029266276384782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698111123) (lf 837768495797583924) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 9371765743541136310324) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 1022407286104293408) (lf 69825364451415) (lf 69825364451415)) (node (lf 2072701) (lf 7305631311597431685142) (lf 2072701) (lf 2072701))) (node (node (lf 8412526037914533249156) (lf 1135019264605519877) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 1135007169977974838) (lf 7047028807) (lf 7047028807)) (node (lf 9003056068993060733092) (lf 140752723607612) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293461) (lf 855780696961450016) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646761) (lf 3375461) (lf 1044939578966605872) (lf 1646761)) (node (lf 132503030849705) (lf 139649654702126) (lf 132503030849705) (lf 132503030849705)) (node (lf 16175079633) (lf 9372081014206750490710) (lf 16175079633) (lf 16175079633)) (node (lf 1135039063399366860) (lf 5903633721598635327502) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 12013756563) (lf 13691314252) (lf 8560262142076933308496) (lf 12013756563)) (node (lf 135802102669463) (lf 126459138850916) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 1022425976594284558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056518695862450) (lf 6789122476433113088020) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684796045) (lf 1135006071070359604) (lf 12684796045) (lf 12684796045)) (node (lf 1144019321196298414) (lf 8486484157588052852788) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510338137) (lf 1022420480512458788) (lf 6510338137) (lf 6510338137)) (node (lf 141304358953183) (lf 855787293360226326) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8486285992611741450374) (lf 1135024762902249558) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 8855419042361449857082) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 1044959921273897028) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 8191201133424225517600) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155659) (lf 3162419) (lf 140750240350240) (lf 155659)) (node (lf 2751782949) (lf 1026940570734198874) (lf 2751782949) (lf 2751782949)) (node (lf 1679563) (lf 8855446063959214129210) (lf 1679563) (lf 1679563)) (node (lf 62129454243913) (lf 1130522267014070342) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812062219) (lf 3424615) (lf 8191327243009885143088) (lf 1812062219)) (node (lf 1080961229026295952) (lf 119858847760436) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353741) (lf 9298167939321234718810) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735143) (lf 7231799294908138962958) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182836929063844724740) (lf 14630469639) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505322647) (lf 131956831289446) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901719) (lf 140752723230734) (lf 8120901719) (lf 8120901719)) (node (lf 8121131061) (lf 6493992585651732906004) (lf 8121131061) (lf 8121131061))) (node (node (lf 103364428988556) (lf 837769595309211702) (lf 103364428988556) (lf 103364428988556)) (node (lf 4094107681) (lf 8412724202890844700724) (lf 4094107681) (lf 4094107681)) (node (lf 53332689952801) (lf 1044959919126413348) (lf 53332689952801) (lf 53332689952801)) (node (lf 140204310388927) (lf 999903580947988502) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597579) (lf 3473723) (lf 855780697229885476) (lf 1597579)) (node (lf 15637749925) (lf 1135030260326170720) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082829) (lf 9298122895628379537484) (lf 114912724082829) (lf 114912724082829)) (node (lf 1049465172316979368) (lf 140753059471464) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13758472331) (lf 3424627) (lf 8560172056890246201400) (lf 13758472331)) (node (lf 12550856883) (lf 12214796342) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 8855473106447699329120) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510795824) (lf 6789122473134578204686) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 16912449541) (lf 1677910037) (lf 1677910037)) (node (lf 8120639513) (lf 8264979110216524578862) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825607806998102042) (lf 1022439171136667668) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800663) (lf 8191201126827155750932) (lf 8523800663) (lf 8523800663))) (node (node (lf 270353) (lf 963872583764852794) (lf 270353) (lf 270353)) (node (lf 6778626117) (lf 8264979114614571089974) (lf 6778626117) (lf 6778626117)) (node (lf 1153045214564909264) (lf 1022431476434206768) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304157569248) (lf 7674566195271317061658) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 188423) (lf 3293511) (lf 8560118003799113007142) (lf 188423)) (node (lf 26941189316623) (lf 1135033558861054054) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027382927) (lf 1035940072535146572) (lf 14027382927) (lf 14027382927)) (node (lf 1958125) (lf 6789194529629104635916) (lf 1958125) (lf 1958125))) (node (node (lf 5435957261) (lf 3441021) (lf 1153035866433257532) (lf 5435957261)) (node (lf 101716973740181) (lf 125358016593996) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 1135039055815180400) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445818464107209818288) (lf 855785093800067086) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14563877013) (lf 1026916381478387758) (lf 14563877013) (lf 14563877013)) (node (lf 11585104749883086422042) (lf 8855473078959908634670) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1024097) (lf 140752723296278) (lf 1024097) (lf 1024097)) (node (lf 113643491687329514818043960) (lf 7231817313704694988822) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1351717) (lf 963882479503720524) (lf 1351717) (lf 1351717)) (node (lf 13490512067) (lf 9298140897932261146678) (lf 13490512067) (lf 13490512067)) (node (lf 107598678076773038304280612) (lf 1022435875017654328) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195149) (lf 1153040262198132762) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384583) (lf 3359067) (lf 855787295105056816) (lf 1384583)) (node (lf 8781505959783715651750) (lf 100067235512366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078755400) (lf 8486529212276024311894) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8389533805) (lf 8191291194421656813580) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812111379) (lf 12080685108) (lf 7969885260326791331908) (lf 1812111379)) (node (lf 31339772698647) (lf 126458467762266) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1022439170599796748) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007219) (lf 1153043559927758862) (lf 2007219) (lf 2007219))) (node (node (lf 120409073868939) (lf 981883683739484212) (lf 120409073868939) (lf 120409073868939)) (node (lf 1423205656064114740) (lf 9371783757939645825076) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 15101321435) (lf 124807321747488) (lf 15101321435) (lf 15101321435)) (node (lf 1153060609606975724) (lf 7305658333195195957270) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88858040197222780681601030) (lf 981902375571374166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094345) (lf 8412634134196832010298) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 124809066823768) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326231) (lf 6936804522011184791584) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3473717) (lf 1153030366995988512) (lf 548883)) (node (lf 3288670245) (lf 119855693889626) (lf 3288670245) (lf 3288670245)) (node (lf 1663171) (lf 1026922977675739194) (lf 1663171) (lf 1663171)) (node (lf 66527500738633) (lf 1022435876628267088) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624254603) (lf 3309929) (lf 855787295641927736) (lf 13624254603)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353681) (lf 1026940569861783642) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974511) (lf 8191029986742780477454) (lf 1974511) (lf 1974511))) (node (node (lf 1237015) (lf 15301640197) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 16107110512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901657) (lf 1130491477332590612) (lf 8120901657) (lf 8120901657)) (node (lf 958565) (lf 855780696156143636) (lf 958565) (lf 958565))) (node (node (lf 6375612443) (lf 963870384875814966) (lf 6375612443) (lf 6375612443)) (node (lf 175925887434784) (lf 8486529193584326639668) (lf 175925887434784) (lf 175925887434784)) (node (lf 53332287299617) (lf 124807321796646) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445881521099734106302) (lf 1153029266813255702) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 1153022670682914852) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 1035953267547095140) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323533) (lf 8486484170782192386124) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 6051198665889813790732) (lf 893027) (lf 893027))) (node (node (lf 9961448974183116652550) (lf 3375481) (lf 8191291218610912624696) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 117660227125306) (lf 12550824083) (lf 12550824083)) (node (lf 5973368853) (lf 1135030259722158176) (lf 5973368853) (lf 5973368853)) (node (lf 141303419347177) (lf 7305631307199385174030) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214797333) (lf 17046741118) (lf 2214797333) (lf 2214797333)) (node (lf 833265998702641304) (lf 8265105211006091182126) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126021967331868874) (lf 1022405086409916438) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 7986667575) (lf 1153029266679037972) (lf 7986667575) (lf 7986667575))) (node (node (lf 15100813457) (lf 1008908580172857402) (lf 15100813457) (lf 15100813457)) (node (lf 918844288368394372) (lf 8412634131997808754742) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153045214162190496) (lf 1022439173015715888) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3293443) (lf 6936768489915630878746) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1237127) (lf 3260753) (lf 999903582021730342) (lf 1237127)) (node (lf 105015240155307) (lf 1144040758250029158) (lf 105015240155307) (lf 105015240155307)) (node (lf 14966939791) (lf 9298239989218691383372) (lf 14966939791) (lf 14966939791)) (node (lf 1941675) (lf 6936804511016068513804) (lf 1941675) (lf 1941675))) (node (node (lf 9731956877) (lf 3383707) (lf 1153049060572987452) (lf 9731956877)) (node (lf 101716973625493) (lf 138552156323916) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1022399588180606988) (lf 52232641372183) (lf 52232641372183)) (node (lf 958547) (lf 1153022669206519822) (lf 958547) (lf 958547))) (node (node (lf 7969822190145161576596) (lf 95666438078510) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911276699) (lf 1135002771931463726) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 1022418280818081818) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 1153006177068728342) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414891845003001860) (lf 1026932874152804428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 9298167919530025418806) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705812644037) (lf 140752723574840) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326221) (lf 6789140497428692369440) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384581) (lf 3539291) (lf 7969840213335401267248) (lf 1384581)) (node (lf 1450033) (lf 119858445107246) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078722576) (lf 1035945570093285462) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389501005) (lf 1153049057351761932) (lf 8389501005) (lf 8389501005))) (node (node (lf 10134659219) (lf 12214919222) (lf 8191327254005001420868) (lf 10134659219)) (node (lf 105015777091763) (lf 139652607492186) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804653068487) (lf 1022405085873045518) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023603) (lf 855766402504769556) (lf 2023603) (lf 2023603))) (node (node (lf 12684894363) (lf 1026919680013271092) (lf 12684894363) (lf 12684894363)) (node (lf 16980091061) (lf 9371864822732938641460) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 1022435873407041568) (lf 17114603743) (lf 17114603743)) (node (lf 1139548161054703804) (lf 8191147084731138834454) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 100617059377319) (lf 1026938369496236039) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270279) (lf 9371864826031473524794) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 17181425763) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195173) (lf 7969822190140798730272) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1153035864554209312) (lf 1204357)) (node (lf 7046832169) (lf 1144034161046044762) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 9298194943326812946490) (lf 14698504331) (lf 14698504331)) (node (lf 108807751488355205487591464) (lf 140752723771472) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11476885643) (lf 3285391) (lf 8560136028093227171896) (lf 11476885643)) (node (lf 3691405331) (lf 102266795671606) (lf 3691405331) (lf 3691405331)) (node (lf 745555) (lf 9298194960918998990938) (lf 745555) (lf 745555)) (node (lf 16040911023) (lf 6789095451536813932558) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782161559) (lf 15436144742) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 17046683768) (lf 1515577) (lf 1515577)) (node (lf 123159866687688) (lf 1130500273425743892) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980549813) (lf 7674674278363839266836) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812127759) (lf 1080963975187660854) (lf 1812127759) (lf 1812127759)) (node (lf 4765294659) (lf 8855473082258443518004) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 1130522264866586662) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304359002353) (lf 1153040261929697302) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 303109) (lf 3506497) (lf 140750240383012) (lf 303109)) (node (lf 3959775243) (lf 125353252028516) (lf 3959775243) (lf 3959775243)) (node (lf 8707800064226900869260) (lf 9371927886321861476428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 7231799293808627335180) (lf 909411) (lf 909411))) (node (node (lf 783705509597364358) (lf 3473785) (lf 1153043562746331192) (lf 783705509597364358)) (node (lf 33538930286629) (lf 126456320278586) (lf 33538930286629) (lf 33538930286629)) (node (lf 729157) (lf 9371981942711529554020) (lf 729157) (lf 729157)) (node (lf 132507057660081) (lf 1153009475066789902) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972959257) (lf 819750798753185838) (lf 5972959257) (lf 5972959257)) (node (lf 101717040758936) (lf 8486484154289517969454) (lf 101717040758936) (lf 101717040758936)) (node (lf 9224371956382669815962) (lf 1022420479572934678) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781975) (lf 1153040261795479572) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422871587) (lf 1080966174210916410) (lf 3422871587) (lf 3422871587)) (node (lf 1026932878649892996) (lf 8265105215404137693238) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811043) (lf 846777891659677752) (lf 811043) (lf 811043)) (node (lf 3383707) (lf 855785094605373466) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335889) (lf 3359063) (lf 6936804530807277813808) (lf 335889)) (node (lf 105015240155279) (lf 1135039056553410672) (lf 105015240155279) (lf 105015240155279)) (node (lf 999913480043151502) (lf 8855419057754612645974) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1859787) (lf 1153022669072302092) (lf 1859787) (lf 1859787))) (node (node (lf 10805715085) (lf 3506559) (lf 140750643249220) (lf 10805715085)) (node (lf 134702322458773) (lf 125358687682646) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110882003) (lf 1022408384273760268) (lf 122610110882003) (lf 122610110882003)) (node (lf 974899) (lf 936853185627815950) (lf 974899) (lf 974899))) (node (node (lf 6107127819) (lf 1144009971924451374) (lf 6107127819) (lf 6107127819)) (node (lf 9224227824150619963546) (lf 8264961099116549947444) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 1022435873004388378) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089211) (lf 6936696430122569564182) (lf 2089211) (lf 2089211))) (node (node (lf 125906229469349) (lf 1080976069815566412) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 1035927977907241014) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 1022431477239513148) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195157) (lf 1153012774809681952) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646737) (lf 3375457) (lf 936853187909517360) (lf 1646737)) (node (lf 7583703081) (lf 131953073193006) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 9372026971011221946454) (lf 16174948557) (lf 16174948557)) (node (lf 16980484325) (lf 855765302590472206) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403111059) (lf 13690830853) (lf 1153049061109858372) (lf 10403111059)) (node (lf 135802505339063) (lf 15033368672) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571270) (lf 1022418280012775438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859795) (lf 1153006176934510612) (lf 1859795) (lf 1859795))) (node (node (lf 10805747853) (lf 1080962875676033076) (lf 10805747853) (lf 10805747853)) (node (lf 140200551866543) (lf 9371909858729212428340) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587351) (lf 140754333990944) (lf 17114587351) (lf 17114587351)) (node (lf 1720444884832141406) (lf 8191183113528157863958) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 127005875298467) (lf 117656670634070) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012101) (lf 9298122885732774887482) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 1022431477776384068) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326245) (lf 855787294031314976) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 1153043561135718432) (lf 1335431)) (node (lf 12416524455) (lf 1035951068658057312) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 1135009369001230394) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 140752723837016) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1206973497100812292) (lf 3457393) (lf 972881985465417784) (lf 1206973497100812292)) (node (lf 12282405043) (lf 123157516910646) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 1144034160576233562) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 7674539167076483022862) (lf 1974385) (lf 1974385))) (node (node (lf 7896026202252887867526) (lf 983045) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120639543) (lf 8264952088618760306734) (lf 8120639543) (lf 8120639543)) (node (lf 1008925627905540248) (lf 1022424877485293588) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147495) (lf 855787293226008596) (lf 8121147495) (lf 8121147495))) (node (node (lf 1288081172622163990) (lf 1144014369836744758) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 14161600707) (lf 1135006070466347060) (lf 14161600707) (lf 14161600707)) (node (lf 141302345441489) (lf 1022420481317765168) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304291885296) (lf 6789122479731647971354) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1351813) (lf 3162439) (lf 8560081975002093977638) (lf 1351813)) (node (lf 12550758563) (lf 1135032459483644004) (lf 12550758563) (lf 12550758563)) (node (lf 14027415751) (lf 8855464088253328293964) (lf 14027415751) (lf 14027415751)) (node (lf 811051) (lf 6936696424625011425292) (lf 811051) (lf 811051))) (node (node (lf 3288473615) (lf 3219847) (lf 140750240579644) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 139650460008506) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852302357) (lf 1144039658134372452) (lf 7852302357) (lf 7852302357)) (node (lf 141303419117745) (lf 6936768483318561112078) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12416393367) (lf 981880385204600878) (lf 12416393367) (lf 12416393367)) (node (lf 11585104750433446281258) (lf 9298167915131978907694) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 745549) (lf 972859989528608790) (lf 745549) (lf 745549)) (node (lf 66527500640313) (lf 6493947550754970746902) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476983971) (lf 1135009369739460666) (lf 11476983971) (lf 11476983971)) (node (lf 12027664485213765386246) (lf 8412697182392592056374) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859747) (lf 882806688678707256) (lf 1859747) (lf 1859747)) (node (lf 3260681) (lf 999903581216423962) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598057) (lf 3178841) (lf 7969822198936891752496) (lf 598057)) (node (lf 96218744414351) (lf 139647037456504) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770662473870) (lf 8412724221582542372950) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1663147) (lf 7969876222341210996748) (lf 1663147) (lf 1663147))) (node (node (lf 14027071633) (lf 11677319173) (lf 1044953873557291096) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 138552827412566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653084887) (lf 1022424876948422668) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023669) (lf 1153030365788028942) (lf 2023669) (lf 2023669))) (node (node (lf 12550627467) (lf 918833288956182580) (lf 12550627467) (lf 12550627467)) (node (lf 4094124085) (lf 7527109350565335220276) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 1022408385615937568) (lf 6376087639) (lf 6376087639)) (node (lf 14020088513050675347516) (lf 7674566193072293806102) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1026919682161262724) (lf 1135019265209892940) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416069) (lf 1144014369366933558) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 140754334220348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326229) (lf 7674638256163890004000) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7379454317793767374980) (lf 3391845) (lf 140750240481328) (lf 7379454317793767374980)) (node (lf 132503030849681) (lf 100067638165556) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101206673) (lf 8412724223781565628506) (lf 15101206673) (lf 15101206673)) (node (lf 1957999) (lf 6493929531958414721038) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 14362386518) (lf 1153040265822011472) (lf 14161240211)) (node (lf 105015642841239) (lf 131956697071716) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 1022431474152505358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 6936696429023057936404) (lf 2007157) (lf 2007157))) (node (node (lf 846764701211852940) (lf 1135006071204577332) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 139650796044470) (lf 8855419039062914973748) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510338129) (lf 1022424878559035428) (lf 6510338129) (lf 6510338129)) (node (lf 141304358953151) (lf 8191201127926667378710) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8486322021408760414342) (lf 1144031962022789206) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 9298140900131284402234) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 140752723673156) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309863) (lf 1153024869437767712) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286731) (lf 3375413) (lf 7674728328156437577760) (lf 286731)) (node (lf 3288670247) (lf 1026940570868416602) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 1008908579166224442) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642341) (lf 1022439174492110918) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3457383) (lf 1153040263674527792) (lf 9597722763)) (node (lf 131953274978448) (lf 123157382692916) (lf 131953274978448) (lf 131953274978448)) (node (lf 123709085556881) (lf 9371954915616207143002) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735087) (lf 7305586271203111387150) (lf 8523735087) (lf 8523735087))) (node (node (lf 12147925139) (lf 14630838362) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 15436021862) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 140754333843470) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566565) (lf 7674584206371291693076) (lf 8389566565) (lf 8389566565))) (node (node (lf 103364831641740) (lf 918834388467810358) (lf 103364831641740) (lf 103364831641740)) (node (lf 4094042145) (lf 8855446060660679245876) (lf 4094042145) (lf 4094042145)) (node (lf 6510288977) (lf 140752723410980) (lf 6510288977) (lf 6510288977)) (node (lf 140204310257855) (lf 140750240268310) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1153018272636338212) (lf 1335443)) (node (lf 12416589993) (lf 1135030260460388448) (lf 12416589993) (lf 12416589993)) (node (lf 112713566560397) (lf 9371909871923351961676) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110232232) (lf 5903597691702104670220) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13758505101) (lf 3506547) (lf 1153029269094957112) (lf 13758505101)) (node (lf 12282388643) (lf 138550679928886) (lf 12282388643) (lf 12282388643)) (node (lf 981902380672499858) (lf 9298194964217533874272) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507192074449) (lf 6936696425724523053070) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214797335) (lf 16912523388) (lf 2214797335) (lf 2214797335)) (node (lf 94300641405253634983526424) (lf 9371783754641110941742) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610245066907) (lf 1044959918052671508) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800631) (lf 1153024868632461332) (lf 8523800631) (lf 8523800631))) (node (node (lf 6509830161) (lf 963872583899070522) (lf 6509830161) (lf 6509830161)) (node (lf 97926681079912863791333380) (lf 8412553067204515938358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 1022435874480783408) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162371) (lf 8191075029336124031002) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3342663) (lf 1153022670817132582) (lf 319495)) (node (lf 11142328842871013457958) (lf 1135033558256893959) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14966988943) (lf 9298194953222417596492) (lf 14966988943) (lf 14966988943)) (node (lf 1941731) (lf 6936768482219049484300) (lf 1941731) (lf 1941731))) (node (node (lf 3288604689) (lf 3473789) (lf 8191327249606954909756) (lf 3288604689)) (node (lf 103916265447589) (lf 126457528238156) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 1144052852273938552) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818464106941382832) (lf 7231952417295469838350) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416458905) (lf 1035923580733145134) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 1035923579860729902) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389402701) (lf 140754333909014) (lf 8389402701) (lf 8389402701)) (node (lf 13872496543862660726840) (lf 7305604289999667413014) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 55528894308389) (lf 981896877879017548) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430052551) (lf 9371927874227233570870) (lf 14430052551) (lf 14430052551)) (node (lf 107598678058756990325784612) (lf 972878682836893752) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244301) (lf 1153043560733065242) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646727) (lf 3391835) (lf 7231970450385677025328) (lf 1646727)) (node (lf 8781442908838841073806) (lf 102266258800686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396644407632368042000) (lf 1026938370838528086) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7584194637) (lf 1153035863212032012) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812127763) (lf 12080021511) (lf 1153030369411907652) (lf 1812127763)) (node (lf 11437512781245968695334) (lf 131956025983066) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122609976631495) (lf 1044959917515800588) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056439) (lf 1153049057485979662) (lf 2056439) (lf 2056439))) (node (node (lf 981886983751221386) (lf 981883683873701940) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107381) (lf 8043699249423435006004) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862875) (lf 1022424878290599968) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513900345131196) (lf 6789194535126662774806) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811084653856798556166) (lf 1008923973201428566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 8855355991966666555450) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563297027211302) (lf 124809469476958) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408159) (lf 855785095008026656) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548899) (lf 3522869) (lf 7969930276531855818784) (lf 548899)) (node (lf 3825541157) (lf 119855828107354) (lf 3825541157) (lf 3825541157)) (node (lf 1794251) (lf 9298185936127558189114) (lf 1794251) (lf 1794251)) (node (lf 66527500738601) (lf 1130522267685158992) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403045515) (lf 3391851) (lf 7674692312553558081592) (lf 10403045515)) (node (lf 3557187619) (lf 12080578612) (lf 3557187619) (lf 3557187619)) (node (lf 8855446076609772716176) (lf 9298185953719744233562) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194287) (lf 1153003977508569102) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838675991) (lf 15301910628) (lf 5838675991) (lf 5838675991)) (node (lf 9076626847213796245654) (lf 138554572243056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103972048137830297584074776) (lf 1022407285298987028) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852564533) (lf 1153018271562596372) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214780943) (lf 1008906381149601846) (lf 2214780943) (lf 2214780943)) (node (lf 175925887369248) (lf 8855464075059188760628) (lf 175925887369248) (lf 175925887369248)) (node (lf 12986944728738332016672) (lf 1022424878693253158) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 9445881521099733975230) (lf 1153030366324899862) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3408193) (lf 7674692301558441803812) (lf 1089541)) (node (lf 1400875) (lf 1035953267681312868) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 8855419052257054507084) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007725) (lf 6789068428839538032652) (lf 1007725) (lf 1007725))) (node (node (lf 9731956875) (lf 3408249) (lf 1153035866164822072) (lf 9731956875)) (node (lf 1482805) (lf 119859250413626) (lf 1482805) (lf 1482805)) (node (lf 680005) (lf 1144037459111116896) (lf 680005) (lf 680005)) (node (lf 132507057856721) (lf 7674566188674247294990) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825410069) (lf 17046757502) (lf 3825410069) (lf 3825410069)) (node (lf 101717040857256) (lf 9298122879135705120814) (lf 101717040857256) (lf 101717040857256)) (node (lf 1126021967331868826) (lf 1022408384944848918) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114783975) (lf 1153035863748902932) (lf 17114783975) (lf 17114783975))) (node (node (lf 123156108083344) (lf 1026922978548154426) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412634141899923931268) (lf 8855355989767643299894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 1044959919931719728) (lf 1859683) (lf 1859683)) (node (lf 3416479) (lf 855780696558796826) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 3342673) (lf 140750240399398) (lf 1368199)) (node (lf 97318524510351) (lf 131950321795184) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966907023) (lf 1135019264605880396) (lf 14966907023) (lf 14966907023)) (node (lf 1958115) (lf 7231952416195958210572) (lf 1958115) (lf 1958115))) (node (node (lf 10805715087) (lf 3408255) (lf 891820491110137924) (lf 10805715087)) (node (lf 134702591025317) (lf 139651667968076) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 1022401787203895308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958515) (lf 855787292823355406) (lf 958515) (lf 958515))) (node (node (lf 1269787) (lf 1135002772535476270) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 9372080992216517935150) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 124807321698330) (lf 53332690034775) (lf 53332690034775)) (node (lf 1007707) (lf 6125039690877872898070) (lf 1007707) (lf 1007707))) (node (node (lf 99517145063587) (lf 1035940073541779532) (lf 99517145063587) (lf 99517145063587)) (node (lf 15503909063) (lf 9371954895824997842998) (lf 15503909063) (lf 15503909063)) (node (lf 134705812644005) (lf 140749837393976) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162383) (lf 6936714450018637217824) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646725) (lf 3244381) (lf 8191201142220318539824) (lf 1646725)) (node (lf 3288719401) (lf 123156980039726) (lf 3288719401) (lf 3288719401)) (node (lf 101553901350691461164236816) (lf 9298194958719975735382) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177957) (lf 5534689832924518449166) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403094675) (lf 12482723845) (lf 8560262135479863541828) (lf 10403094675)) (node (lf 101717107957911) (lf 125359358771296) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976533143) (lf 1022407284896333838) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 7969669061156398088212) (lf 2056419) (lf 2056419))) (node (node (lf 10403094669) (lf 1035926879268028468) (lf 10403094669) (lf 10403094669)) (node (lf 138551150198964) (lf 8043744285419708792884) (lf 138551150198964) (lf 138551150198964)) (node (lf 14967070935) (lf 1022439171941974048) (lf 14967070935) (lf 14967070935)) (node (lf 2089087) (lf 1153018271696814102) (lf 2089087) (lf 2089087))) (node (node (lf 127005875314855) (lf 1026938371845161046) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012103) (lf 8043744288718243676218) (lf 15638012103) (lf 15638012103)) (node (lf 135805189808295) (lf 17181728958) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227941) (lf 8191183119025716002848) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 8191327234213792120864) (lf 1335429)) (node (lf 7046897705) (lf 1144034161180262490) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 1080966173204283450) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 1022439175700070488) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624369291) (lf 3375473) (lf 1153024871048380472) (lf 13624369291)) (node (lf 3959840803) (lf 112162400469046) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 1080983765390327898) (lf 6107619411) (lf 6107619411)) (node (lf 2089199) (lf 855768601125404686) (lf 2089199) (lf 2089199))) (node (node (lf 118209782145171) (lf 16107044869) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 139654889193596) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905540248) (lf 1022418280415428628) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443547829) (lf 7969822183543728963604) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375563287) (lf 100064484589622) (lf 6375563287) (lf 6375563287)) (node (lf 13356277955) (lf 1035926878395613236) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490641) (lf 1044959919260631078) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304359002337) (lf 1153043560464629782) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 565253) (lf 3522881) (lf 1153043561404153892) (lf 565253)) (node (lf 11745452195) (lf 125352379449351) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027697804) (lf 1008918474770874444) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 909387) (lf 7674521151578461880332) (lf 909387) (lf 909387))) (node (node (lf 1187857) (lf 3506553) (lf 1153049060304551992) (lf 1187857)) (node (lf 33538930286613) (lf 131953878499386) (lf 33538930286613) (lf 33538930286613)) (node (lf 729109) (lf 9298240002412830916708) (lf 729109) (lf 729109)) (node (lf 141303419314385) (lf 1153011674090078222) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5973155865) (lf 837765197128482862) (lf 5973155865) (lf 5973155865)) (node (lf 101716906541208) (lf 981880384332185646) (lf 101716906541208) (lf 101716906541208)) (node (lf 794715) (lf 1022424877619511318) (lf 794715) (lf 794715)) (node (lf 16577781943) (lf 1153043560330412052) (lf 16577781943) (lf 16577781943))) (node (node (lf 11208532131) (lf 102263507845178) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 963870383869182006) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 1022420481854636088) (lf 1876195) (lf 1876195)) (node (lf 3178761) (lf 8191183115727181119514) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598033) (lf 3424599) (lf 855785096081768496) (lf 598033)) (node (lf 131404458762415) (lf 138547391594616) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071971074081079438) (lf 981902374564741206) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1859755) (lf 1153024868095590412) (lf 1859755) (lf 1859755))) (node (node (lf 11879456909) (lf 3539327) (lf 972891881472720976) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 126458199326806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 1022413881831981068) (lf 119311441748167) (lf 119311441748167)) (node (lf 811059) (lf 999903580411117582) (lf 811059) (lf 811059))) (node (node (lf 6107389979) (lf 819754097153851444) (lf 6107389979) (lf 6107389979)) (node (lf 9224218816401005428890) (lf 819754096281436212) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338135) (lf 1044959918455324698) (lf 6510338135) (lf 6510338135)) (node (lf 2056411) (lf 855771900197208086) (lf 2056411) (lf 2056411))) (node (node (lf 810740302977712260) (lf 112159112495180) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416071) (lf 9298194941127789690934) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229092) (lf 1022435875286089788) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227925) (lf 6789194540624220913696) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384601) (lf 3490145) (lf 972881984928546864) (lf 1384601)) (node (lf 7583703057) (lf 11677925422) (lf 7583703057) (lf 7583703057)) (node (lf 15101206729) (lf 1135024762164019286) (lf 15101206729) (lf 15101206729)) (node (lf 15906676941) (lf 1153002877996924942) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 13691297868) (lf 1153043563685855302) (lf 12013723795)) (node (lf 101717107859607) (lf 138553498501216) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1022420479036063758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859763) (lf 6051252713483388846100) (lf 1859763) (lf 1859763))) (node (node (lf 12684894357) (lf 98964972961844) (lf 12684894357) (lf 12684894357)) (node (lf 140200551833775) (lf 8265123228703135580212) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621479638) (lf 1022408385884373028) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1720444884832075870) (lf 8560117995003019984918) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 127005875364007) (lf 117656804851798) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564335817) (lf 9371909862027747311674) (lf 14564335817) (lf 14564335817)) (node (lf 9076843046387410583718) (lf 1022435875822960708) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162407) (lf 7674692299359418548256) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1153049058693939232) (lf 1597575)) (node (lf 15637749927) (lf 1080987064797626464) (lf 15637749927) (lf 15637749927)) (node (lf 5436448781) (lf 9372080998813587701818) (lf 5436448781) (lf 5436448781)) (node (lf 1080992019110461640) (lf 1044959923018727518) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 999903583229689912) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 125356540198966) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 9372081016405773746266) (lf 14430134467) (lf 14430134467)) (node (lf 62129454063665) (lf 8191048001141289992206) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963870386017198214) (lf 1089656) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825639465) (lf 8043600166933097791534) (lf 3825639465) (lf 3825639465)) (node (lf 123159866572952) (lf 1022425976996937748) (lf 123159866572952) (lf 123159866572952)) (node (lf 8121147479) (lf 7231970434992514236436) (lf 8121147479) (lf 8121147479))) (node (node (lf 1288081172622163982) (lf 1144014369970962486) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 14161633475) (lf 1144013269855305780) (lf 14161633475) (lf 14161633475)) (node (lf 123709622460577) (lf 1130506872374657072) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304291885280) (lf 855771900465643546) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1613957) (lf 3211591) (lf 1153018272770555942) (lf 1613957)) (node (lf 12550758539) (lf 1080990363332509798) (lf 12550758539) (lf 12550758539)) (node (lf 14966989003) (lf 1026932873280389196) (lf 14966989003) (lf 14966989003)) (node (lf 1007659) (lf 7231844329804901122060) (lf 1007659) (lf 1007659))) (node (node (lf 5435957263) (lf 3375485) (lf 7969876248729490063420) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 117661435084876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063285182484) (lf 1080990362460094566) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 9445818464107210014928) (lf 855780695753490446) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14563877015) (lf 981880385338818606) (lf 14563877015) (lf 14563877015)) (node (lf 11585104750433446281242) (lf 8486529190285791756334) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1024091) (lf 1022435872735952918) (lf 1024091) (lf 1024091)) (node (lf 13872496543863466164312) (lf 6789095455934860443670) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013854883) (lf 1144016568860000314) (lf 12013854883) (lf 12013854883)) (node (lf 12027736542807803314182) (lf 8486484158687564480566) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 1022424879901212728) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 140750240301082) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 8191183127821809025072) (lf 79791760605869320014184452)) (node (lf 105015105904783) (lf 1144052852743716988) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 8855446079352376918102) (lf 1712209) (lf 1712209)) (node (lf 9224444023323630321834) (lf 8191237151226128269324) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14027202705) (lf 11678031918) (lf 140751985426520) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 139652339056726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 1022425976460066828) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056437) (lf 1153035863346249742) (lf 2056437) (lf 2056437))) (node (node (lf 14698111115) (lf 918833289090400308) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 8264979113515059462196) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 1022413883174158368) (lf 8523604059) (lf 8523604059)) (node (lf 141304224719037) (lf 7969714098252183502870) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1026919682362613892) (lf 1135019265344110668) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973286981) (lf 7896125300132025040954) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 124807724646468) (lf 1892455) (lf 1892455)) (node (lf 3162391) (lf 7969786161343779700768) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1138699) (lf 3424613) (lf 1153029268558086192) (lf 1138699)) (node (lf 97318457376912) (lf 102266661453876) (lf 97318457376912) (lf 97318457376912)) (node (lf 16174948497) (lf 8486511200076538052698) (lf 16174948497) (lf 16174948497)) (node (lf 7584211047) (lf 6789077437138304417806) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 14362402902) (lf 1153043564356943952) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 15301804132) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1022435872199081998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 855771900062990356) (lf 8389599349) (lf 8389599349))) (node (node (lf 87971266199692) (lf 1144013270325116980) (lf 87971266199692) (lf 87971266199692)) (node (lf 139650796044462) (lf 981883682867068980) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510338081) (lf 1022425978070679588) (lf 6510338081) (lf 6510338081)) (node (lf 141304358887647) (lf 1153024868766679062) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8486322024707362447494) (lf 1144031962157006934) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6107537483) (lf 9371927876426256826426) (lf 6107537483) (lf 6107537483)) (node (lf 66527500755045) (lf 140754334285892) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326247) (lf 936853186835775520) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p38248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x453c36d5289840a365a932d26500bd4a1e127825506b14a1602f926501454a0e346847b0d7d4a06034806d04fd49fe345878ca4fb1a242f9527ba16e40b42e090a6a4f300f401f8fcd1fe217047f45277a28e20b293ac2a5061549ce44f8880a4e31d543ac825506fd49be34285e28f7722ac3dd805ea4db11b4923d24700bd492602f9249039149ae09e807ca4d309440fd47df91761f7a927c147249d228e46188a30db51f5645e87d4a4cf017c04e92658f8a1ee2931c5410a76272a614c549185130e693185370a7a30e2931cc850a8630ca930c3d108b9497e246807ca4bb0ba446888159166205292dc70f24b322cc452c8a50db52026461880890bf22ac42f47cf91761f3a92bc53d18a1495642487c5917a1f12929c37f061549460a4924f81b601f2926c36111c9356606e807c9a8f35640c48d46940b281c502807ca497017c0e592498fda1ee2923c7bb1156212a3f7c8ab0fdd4916069807ca48744541c55241829601f291fc129026e134291bc341246e149291ec313061603d409e811aa4771d5c34b840f0f261bac29652238eae14c42978651244548e615682ab238547463aa869923a148de413883910d948d63aa872f0d221e32919c751222148c611981c8a45f4414916c0db035d47ee8fd878c90af22cc42b522b8abe1dda465c839104d221e44f8886903f232c40f87738e9a1dcc36a833ca4531d343928772a44f451c45f52258d4609b413252238dd61e4a8d6c7512359488606f848f243f01ec143521d850241f290dd1bf0cbd486639186850ee1485e32a86f50a654856207865ea4271a6c32f5211a20a089c19b520f89de0c4a906c47508ad482e2028430a4130fd403e52078bf61afa8e3c759221a0d5c88782ab055a471a902c6710f4544f63ac87690ed61b9489e47bd8f7a017a886c7590cba08f411f910ca407125c26852018eb20dd43c851ff8bda18928fec6730d7d47ee3768350a3f31a043b848919122190a8fbc68b0f1547d63b486e30a5947ce398878aa3e31d2c3928774a38b1d6437c82ab055a471429a48c18eb20584298852f0cba1be41ac47af8f5e23028f7c485086d47b611c865ea3d71d6411c83750d321e4c3768358a3d31d6c3ce51e78eb208e41ba869906a21bb43c94865919a21928f2c3cf221144e63ac9138a3c71a2c3c851e1a3b6197a43bc1111f091ec63d888768a3303d409045158a06134227ec51500f21462141c22904fd0a061418073050113de27e86eb09ed477e34391dd8e9a1c9c3b951db8822103401651d9a346475e3a687230d0a1dca2f3c5b30bcd47562dc8693079e1cd42fc51d38f2a1e328e8c3750f19473e1bb878ca39b087c10c85d6a39716e42de81fa90d71ec443551c99186219a8e3c415238b104c01651c38816101c0165143a286219a1cfc097073e03f401651c1910a23428dfc5bb0b7a00b23bbc74d0eed46f633c876aa377444c44b51b98d0246de3a68772a36b15a428f51b38cee197a8d8c5b70e2619d42eb51af847209a28d1d1a511952216459888486630cc432147798ef2468c12351ad85220cf28d5c23105220d128d4c13f02311dc63a68770a34f052c19b51a5919a22fa400c89f1001468e400889f11a546860fc869503f9467e076810a8f7b22543de519d85521bec07c830ca33700f410c81b703b50b86179832c85af0b5c37282e0a333013c10d825103f1465e17a8334a32b1274297519381e603c437d5191853e0d428c7c1190e72046a8c6c29d0619442639b9108a317166c2cc86c4a313135426e86faa30f03f429384a6a30b00ec0a1807ca30717b41f7916ca30306dc0ec81d70e2e0b6a8bfc1b703b1096e12d834f037a09028bec44b22f60f442218397086145ee1f483eb086145e63499177880a197a8b6c04f22d945d6027821d00f945ce1bc869906f945c60b781731df945be204865ea2db07f401583d0a2d713b427386faa2d301441f7807ca2cf407c34f9014a2cb3f843c18fe2a2c71d641be51618b721d5439786faa2bf05a40b682dea2bb05d40bc82de8fdb22f43f65159843245628adc147035d456602781b703f920f645d883ca2af120403e51558ea619d43898766a2a70fe403e47b5917e1ed440f88a1067a18f436d51518c5a18cc36d833d229f22944598822a25b1d5c2b2912ca29b01c428b514b8926140c26751498d3611728a3c8cd103d45163a682910e4e0d148958772a2871ebc467510ba21614d28a0c74d0d0e08c43bb912b068144fe18b838ca27b19341a8513b853e0b7a2eac5b70ba944e61a983550dca19343b651378eae102429948378ea619e4204876d0dc614ca3d9c7b3106d44d60ab834490eb444c43a513382220672898c3a9005944be3ab849d0ade44b6207852ca24f1d5c24e856f081e14d2410c74d224e1ed445f912110421ebc46787750eee1b2c315875ca2430cfc3679120a257233c894c8c31041449e3a6881f11960cfc36a8774a24b0a3419e512383520c841c65121868218cc3ae488f8bf61d02198c8c3111d0cbe1988077065d447e37f866d0eb9447615282ab03f9446e283871f22331c141908742a22f1d3c0ab8340a22b20b4889c8cd119544463938774a21f14cc37c8356a21b14cc885c4a3094a00b2884c5b90d2a07dc2fc51078e661e4a882c07100ee0a1a310c23114ed187e30f807b0c41) (ReplayFast.packedGroup 6 0x4c3e1b5837ca61b024c22b487990f222b2985c1a92613406c80684c91ec54c1e33b83ab0ba94c163a6828d0ee24c0e45188cea6030c5416c52e38cea4b8a97fc08f01694bf63d788aea5f704f408c52f98296147a97bc7010bfe1d0297ac22b0c4d4bce1b38356a5e31ee43fe81e4a5df052c28d52ed84720d42413c82710cd4bae2ff923d8cd648f28fdd1fb22054ba601280b4a5cf0dac1bc52e582261f7c3d652e38e261752970c64b0ec94b7e239840508a54b7634c91f2a5b71a643c852d9881e14b296bc69723e54b56114807ca5a319e43b252bb8d2e15b43c552878e6215d491852858452188a937c0f5023149a6381850b0e7d498627b84f509420462927c563093a14b291ec3a50b8548de283873ea4631a5c3c544558ca211528fdd0b50e7a44028fac39707a1474e2ff873ea39f141439f51a580924b528c3c04925a146060189284a2fb1d4491b47798e9a1de28b8c2230665024e0258092a2a3006493051359eb248f2885c7572215449601e91808c5f18bc8a851218e964482888c75723e9443e3aa91fa919b01448be48c38eb2443a45ec751226922ee2d992ba91671d548d248b18eaa473a455c759250d22a63a89124914f16cc93748a1809e49a244fc227249d227601a923085c304f417048958eaa474a449c74d222122460b59170911713548c3488381ae0a1a1a0c7510681170e2d885c2820b00cc08245e38b66178a0e5c0350395073601a81cc839300d40e443a7806e0e9a050c03101410276018809c813f00c404f40a38062028a089c045022502b602180ac83cf011c0f341e9808e07a20f2c04703c907ae02381ea877f01241df43c180920f021dec04907790f0e02483c28eeb1d343ba45e58b661792428c8c310a121f6461887c8f7f23343df4879919a220a42ac8cd10a9204646688108ff722543fd47f1912a1fc23e4c8950f91213644a888a908722544264841912a210a3d5c8ab0f5520ee455883a8faf22ac3eb48399156210240cc8391031203e41c880e90b321e442c47e990f21fa2446c89f112121fe44f889c90e722cc458480b9166202a429c8b310a521c6459887e905720ac43848639056218a427c82b109d211e4158846905321cc446480590e620a2401c87310051ff643987fc8fe721cc3f947a9917a1ea214dc8bb05351e9e45d87a68fef22ec3fb46db91521b6a3e0c8a70db51efe45086da8c87224c321429b900a0a6a02fc7c100bd1ee63df805e8f6f1ee402f47ad8f6e017a008c7ad00211eae3d580108f531ea40084827904e20e446b877090cf157c0ab833f0db21d341a086410daa18e43b888cf1186219c292433d8ea20cf21a2c75106890cfe3a8833e86871d441a1511f8e96447a292c74f0a4917162d885c48b8f16c42e345c98b6217228d4c04d235149fe3aa927ea4fb16e493e52ad88ea4ab2955c67325554a7e339929ea3c71d548f151f78eaa47da91dc5732475480634c9200a3e71d548f9518f809a463a8d0c04f234147362db91cca33f00ec8cf4519809a14628dec753237946563ab9194a3231d648c8517f843245fa12dc09504b5460e10f918283f3013c0fc41fb809e07ea0fec04f03f90806027820087a301441e8478f8eaa1e3a3c6c7550f191e463aa87908f171d543c547938eaa1e4a883c755220d07fe02781fe83b300f40ec511d809e4472298c7570a6114be3ab852e86b31d641ac45358eae14d2296c7570a5914ce3ab85328ed31d4c3b441c38b7a070a1d0c5bb074117e62dc85f88237013408d411d809a0472090c04d0241047e026811e816b012c05a40a9807202a2085c03b0215046602681188baf16dc2eb45db8b6e176a2fbc5b90bed17d62dc85f48be716e42f945f18b7217c20ebc03d03ad077e01e81de83b700f40ed41dd807a07721d7c03f075d0eb601f83ac876700fc1d943b1807e0ec21dac03f07690d463ac835086a71d641a943558eb20d521abc75906ad17662db85d88bbb16dc2ee476d8ea61db23b5c7530ed51d9e3a987668ecb1d4c3b252b18e964ac27d0c03d1f41485e3ab9216a397013c8e547a78f4e004296ac0cb25a14b4e2ca8516a03f0e2480f52d187ae49b2049c0b50122024c32f52cf9dce062c7e4505383c6180c82952cd961e09cc53c52cb969a09cc66252c987a216ec1ce86faa58f1bec07f8098a58b195c11f823d0df64b0e24f84a10059026632b8655013246fa960d03b20aa0b947b452bf9ffa425c1c49072a57b061c0c0808901514aee34285e4a5730934125830aa56f08e41b88268a56b012c0278266a56715642af8c84a5631d3c3a68c9ea55f014427b5261804a104493052ad8d1a101422c4fa180ca00740ed4f59809a013c1894eab9d563d640ca8fa0a5571a3423a86c4a5531a3423f86c490f7444c43d52a784621a1c40fc74b103d26862a489a0a54b1c1c334875d8e961d72951c35f11e14a868198f270572425a94fc039007e121421d529d8b2a06ba94dc03b007a34646bd82b91b6d4a66346847b08b5445688a838ca24b08c489252978d1a11ec36252958d121b028d2c37324fd207e3ae91a5103d4a4e2ad8770a52306a41c651d991921ecc1c550d18e9647643ae44d789ae1bea867c28d05792206440889f10193e0686890cf09923e02947c28b062e0b9a946c6530d892296459849111494a2e1f19264a29f)) (q (ReplayFast.packedGroup 6 0x1f6c3e58005820a001404e543589c6046aa19c4c10a2d50c617d82ef0df550be17f86faa85b1fcc3e5542b87a6147aa14c5d10761509e002809ea84b1fdc3f5542385ca06c40f453c9a792027aa10c2b9020a1f643e487f1013e001c0e6541f810202b2a0ec5cd07611dce88991470ee5506e417882d2252444c3b954198dee1ba418754178ea21b44446882511a61dca368c6d10dae50568db9411a2560cf2a04c22103b54fde11181d8a7eb0a2c18b82bca7e306c40e681e90b7e177c3125209807e4822006c7bd00be1f8c4238113001a0ef29f7c3e30b1a032493653eb8ba20ed29f1c75927ca1d4c54887590ea634361ae8aba8697021c05440b38d1a11d4339840527c602cc229845906961b0c1158d0d0ea61d643aa879f27d645a40a385a6a7d702c41bf4d0d88ea1a34339840501661164686940898ff151429f8c7ea4e3127427c485190a222ba8d2c8730e81462e42c88b68a9f1c7c283854f099d45ee1af8adca2c71c8438f8bb89c1f1efc4564d958daa0cf21a5c68d08ea101405984590ce6343493840b39a1a19cc23a868d01661b0c93884750d1a101422b84750d1a19cc05986c3044e1e0c68684050696365419a807122c64fd26cac2f505e249f21a5c2270f0610149fb879f0ea6197c1268e0f06963652707c07504fd365620288cd08620f241d840b3880a19cc23a868d045602cc22b83ef282211d4202868d0166115c1f783cb0c2e3652702c14305920cda6cac4750ce610149f7446b840e07aa232c46500ae11aa059c7831a1a1014339868d089e02cc6c185f90dce1cdc32f825f0701360e1788261070102ce227804b0456503435c87831a1a11d4339840527c61a3434e80b29a1b101433984750b7216dc68684750ce61a343618d830dc2089c2dc84051b2a11649fb87830f3e1bdc70280510dd21bbc9f592c89c0b10148bd4da982860b7a6cac6e90dde16e4202844f01a24fc26c1c227080a346e9f484569a2b380c6c985e11c313436115862507ea10c2059d4090ea61d6432d86f10de61e7c1be837f0af2462c17880b1016610dc21883f500fa461431281230ba20ea40e1802d01fe05cc6868e051c1e36546c18da9040e00d48d24d0d9a1a12dc68a83871a35343625b8d0ca4e3034412a92710125504e179811ea8230d2c312540f80e601c419b5409a812197aa06c2f3281704f419a54098122097c20280b5019a10daa03cb13280b0d7c55c54038e061c445cf51c1a58613e2453c72323ae470445353ed8dda1be427c434b8b6e10143c193f70f3e1d4c389865f28064fb48b5834b06f9500e3a982ed22d64fb2a00c23104914fc612a93f123ea10d49ffc08701694ff603c8334a3eb0fa48fa53f1844e014420293e3078e01f409e84f90dc61be437a93f0a7f71c8c8eb92f727f321cc46853f78ad223329fac65f049a09fa9f9c1b103914fc68b593e908b14fae1e48753080a10c49f4845927d645aa9f7c3b108614fb68fa8430a7d716dc1d853e984aa034413f53e783520e429f2c35f06c629fa9f1c03f007210d29e1c2a527854f8609d811ea7bf1a4c0fa85f8a7bb04143ea87e0a7b71a4c32f53d9832a3aa29ebc64d06ad1cae145872aa7ab0a9418653d3862a0e329e8c23927154f3e1ba823923a21bb41ac53cd8d2e4ec29bbc49326ed4f2e1528373275e4ec29c8c2a506e60d4a335c66b27214f263e487d8a78f0a341ae833ea78b01c414253c386e24f0611c8358a77f09b41c853bd8e361dd290dc37524354eee0fb8312a773495404f53b781ea046a9dac31727670a2c17453b18e660dcc3c653af8ca60d629d6c231222d4eae15286faa74321b443588cb11aa4e823bcc6870ef14ea63498735079e17c29d3c3fb0c514e961459258a74719041a253a18eee1dd431c86d506894e7e1b088a8a6b71a1c3bb510fa6b6443c3b348b18e661a64458539d8e3a49629cdc23111794e663198342a72f1c5c37d53958cd22bf29c9c69906ea1e4a9c8c3a50b914e3e1b3829f267a4e229c6c66d15914e2e1b39190a7130d9c9b85387853e4b148c8513f86c644fa9c2c31d0e854e0e8d18774a7034b141ab537f8e6a1bea99cc69326714df638b85d4a6f7021c01653798e6a17e29bbc11126eb1414268537382720462923c3e5248d1cae2d9872b24b14dc614f8352a6df17ec2f9536d90e61d0a9b5c07b00ee147a9b4c7c109a14d9e088872d0a2b124c28a52038222480a9b2c291067d4d8e09f811ea6c3203c36d535f843a07fa9aec5fb0bad443e322864d221d4d6e36e86e50f1a194c1a8521b8d3208e4887416582ca058c1a7921aa6b305841be53578292147c9aac075035d4d4e3208524a6a3051c19a534f8f6222da9a6c071091d4d2e14f82da9dc33e4c0c78ee0a69304ec08c531389264c4a9a3c3690ed94d160b091c6a687058489b534190e6208a99fc29f0df54cf61ab82390701491e9238468a65f1c0c285932ea67710242965339879e114a99bc39b07594cd639786910f154cce1be90dea6631c4492c532f8e361cfc996c8ad22261dd2995c83910954ca62fd83b70be14c7e8e6931f03f14c9e2fd93258a021cfa991d1a30eb94c8634a85f0a63f06dc2eb531d8eba489c19f47c190b21f0298dc6910e5e17e42f8821f0c514c660c48f86a62f087c0fc531589723cda989c505099d4c4633a87130ec9) (q (ReplayFast.packedGroup 6 0x2fbe46388bf10fe451c9cc86a0946f1c4c3b6497982be056c01645d38d021c6c8db45518ab615445f845cd97de15545fc42ff87de47fa16ac0451d1e011c75c80491dba0bfc2e982f71d9a173438b951d1dc625e41f783e91dce0b5476d49798e2e011c75c80491dba51ec76d91ff1dce0b5651b8eb709720b5473b45cd80923b742e6951d1dc517368cf8e7700923b7425c8edb07d2467c73b82ff00923b741cb85cd28f5174e17f80491dba25e42718ee32306547c73b95211db60e5ca3d87170b9b17342e98ee6aa43547c73b80491dba25e427184b91dc5547e8c180491dba25e42718ee305fe011c75c919f05aa0b4438b8eb71d9a51ec76d8a371dce47fe10f91fe946f1cf42e08a36a8f70e5c1d8518380923b744bc84e31dc60fa425a8eda92f3012476e951f1dc625e403c83e9023a3b6c07684b91ced25e6a8f8ee300923b740238eb923063b9c09082ff005203b473b85d30e2e0ec425c8eda8ba70bfc0238eb928f63b3439e897909720ae476d8eb70ba60ec2a8fc0491dba04fc4f642ff80923b7417f951d827e546e27189ed87da146a279c5ef03f913ae207845885ff13cc75a813b008e3ae40248edd1a0e341417f84eb0bde521c08c44eb808e3ae40248edd1a0e34149a48029004e03dc0fe84eb00f60f4217fc4f31d6a04ec0238eb900923b746838d0506020c1c17f82f7233a13ac08d44f3808e3ae40248edd1a0e3414a8d84eb13da13cc1808ed889e7012476e8d052a36341c0238eb90bde521c09084eb89d613cc37d551b808e3ae4a8d82ff037e5474a058eccaa3b0e2476191991db1546e10d821d285f3b0c1c48ecca2db1f5408249ed9dc6011c75c80491dba341c68291f51db645b48ac91831d6e176c77385c113da141451b516da2da0c0418382f7233a046a8b6c07900ee0f448b6839d060e50baa8cc21d03f9545e8c7942f0231467e09c919eaa2b06dc0eb454f892e153aa89c2ab047a0d4298bc5f9262e17c2a88c5dd044a1752a51c7012945543e06b80df0869543606a84368d6b033c97f46ab8d6a1aac32f550b881214c28e2c6f92389442e32e823d047e442aa84c4970a494db6449831d26da2342a83c373220d54161158147066d1b26202847526711b1e36486450d8d540e33984850d7d540690b865ea9ff04ec08d54fd8df2149c8868358a9f70f3c9d494f109fe17e48d4821f004e07e2302c2110c0953e62b88792a9ef534c35054f5827a047a8e2c535082a4712a79c49d09e953c61e7873509e94a4e3929292a9df149c8e354ed8c0e1cfa98ad0f3262a44029d5c759275553ae8899218a9d3232c46b91b6a9cf158c8ca54e5881e114aa71c7950ecd5386110827ea9bf158c99d54dda9421cfaa6dd1b729b318e419e54d7901621cc92c82bf095a1d0aa6ac74129a721cc44d50cf8642433aa68c2a506a1533e30386a2867718f419d88a2a99b185ca65c6890d7d532634591f2a98f4fe48db54c58ada4cd2a61c321051a228c4578740a6c34fd41459360a983159c3c554bf844a077aa5ec3f5076952ee14587bea9731e6c96854178d02505aa5bc157278d52d693b838aa9671d5439994b1853a1beaa57c7370df552b60db81f8a9231a0438d8607292246daa55c47324154c0646988d124e621cc2e28741038a4c02a54c14f10415266a4c88d2a94f158c27a487d90fa22628d2d1a511a1529630385c529421d02a51c6070b85528643e88aea93f0524a4ec0dd035d526e151810705b5526643f86a2a92f04348c65495a3761dc2a49c161093a44da9c3c759270d52468dd86a0a91f0bf48d4548da91214dca45c54515d55226570853f15ed45e68bc83d0a90f03e407b86faa90b08dc0f994838d2a0992a40c0270046033c09d80b503e20462a3bd4770f5950d609f9434887710ec3258432a8ff0aac11e8356a8fb03244258466a8f704f410e82f7066551e62f081e70786211c3ff517787620eb433b9176a8ef1fdc0f282430169172e01880c50f5910a61fa84410cbe172c21483ae8bd317a427083d0a8eb193432e8436a8e7051c06792088d4f0fe424786af0d4e197aa38c2cd021551be1fd86250bba189ca32c66f0c491f9638b85dc88b7211c3f2445588aa116a401c6910f2509e63dc880304f118160238035036218140f387f70fd61eb430481caa8b3519431352d7a5ae51640d4857909fa517c80d546d80f64ff2a35c0df091d519e03d946580ee145a9e2c0772789518e0a481aea8b35164a32946728c551a63999230a8cf4b5c2bc84fca8cb4b5c2bc946526ab05249aa9456a8cb516487f85872201518e2be857b21f951863228651086d517688281aea8b34b5c34e857901ba456c0d7807900ee052409d945d050e5162a2ed45d28bf142c2818adaa8bb42cc8808f95070643240b681971f89516e03c81aea8b315e4a2b90890af6421aa2bc1490a3931b62fe8c6ca8ab451ca29c82d0719492e34f91028c0b00d430285fd2495514606d828500ee06baa27c3db0f75513603d8284a897199438583630eb9512639b869503ee17caa23c87f1065511638a876c885b1094216865e8623083c01a804502521ef2184c3110dda0c22a21c13101c613240895441880a10daa1fc01f00f950f615482a306650d2e066834aa87703ec37d5439844a009c8c982d5286f173c0ed47cb80b6015c02e81c90fe6) (ReplayFast.packedGroup 6 0x52c19945ef80ba0cba279c20320e2082c81d81fd234217c217fc1951d790b0e02e80591ed2080c0138d9d1b3e57f483682c305fe3c2c9a8832f1fb20a8c16f84f320e2082c81d81fd0bde1bec07e81891f5913ce01495fa85ff017410180271b3a367c0a1919306665704279903a8587017419786e30dba36746cf82c30e2e408c102821120760bfc83855fd80ba080cafcc14b066957160a595c4abeb0e541de405d80ba408c10295f485f30fd41d8405d8052017417c87392076082c83895f720da57e41668f0b2bf712e4a149066abf3080c01381db0ba2419c25c8f0b0286571202ec05d20e2082cafad03b05e2419202ed5f500b957de0a595f2abeb36746cf94391e1600a4161832b094250a483384b920da57ce1fd851aa2db0654837844f1d7901766ce8d9f055201647b48203004e076c2e786fb01fa3eb402e8147060f06247ec405d84060cda02cc2031b3a367c02c805d20aa0bdc17d903b0416081483895f32045017602c95f51b3a367c104820f042e40ec8119071060e45b202cc20300b2415409e805ca817006c00a83f11ab101660768f0b0052083c10b902320e250a48338059027e502a02cc21720e200a410790232852419c0768f0b00b2502e25c906c80b300a41079023042e41c4a14906707f6016428d516da336521a02cc2030982016482a805da8160cca02cc0ed1e16017402c820301c2009c6ce8d9f0412083c10b903b204641c40fe85ed0bd6177c8349487072a466c1e082af22da20faafad40b20aa082481d830120c9502ea0590712bea080c6ce8d9f2bee0bdc39b903b2be6081481155f7827a080c19a540b8406082c10b903b20aa0bdca0555f58406009cafa90710416085c81d956520a957d60768f0b040636746cf95f5290e1c5c31283fb07ea41b425c9066abeb03b407b82030dba0b6c09e82fb066957ce07c8027290e0b0ca1b55f183fa40eaaf7c0d32bdb3af4af5c18f03163da407a8faca72f0a749cb439380520e4c08d84c1077957a61cb83e90759579e1f98516abcb05ac7d655e3818a107404f55e182ea05a47238fad018a107caefc083013d20e639885752b490026425884910721f1400495dd87ae0ef2aedc22b00f957660a480cf035d575e0ba8e46abab098483255d383363af2ae8d4870235573e17e83050df55736076811aab9708948b455c98e661e3a3c8c6970f21571e2d09072ab8b08ac19b55c387ee167c28e40098012027aae0c209040a41541669022a89f0124a2755bf802a006c03e42cf8026006403e42c3859e0b0c37d55bd87ae119aaddc07100ea147aa19c045024a1eb43ef94330225509e42588490fae1f14a138104ab7308ac31255b782160b1416886faab6b47d4ad9c6930be5023623984fc8117022c046865eab63137cad555af87ee04fc26f8516a8530fd4a14551584325452ad6c30123310efe1ca85e1077d56ae09f93b6ab5300e406a807ca7730f7405f841d01024ee423455a78882112432f55a58d2e1e4aad1c455080a114ca3095a18d364ffaacfc35d1151134e38f84930e061d0c456885509a5567637f875cab3715d49c9542d8e4e0c5c92191b6a4af0e6c1d94c29a85a30a261cd257193d30a661c8545185150b629f8c3884b3093c12c865e884b0364212808d01510286050942d27e5566607282b90209565e01583cb03f5466e2e7919aab2b04fc26f811aab2706c4023924883d31ff40f4559180ea01cc1d8958f8056076aac6c4e901f2046aac5c0f52351453603a914cab13008c05a5587840a06c40e655858456088c2eb515381be454aabfd57f1ba1560e68885e11a3d56062648d429b37366c6ce83891b6d366e1c283871b3555fe1c28dbaaafb023c8df555f809a013ca0c5303892a4c0a6bcd55f1af236dc15d8d16aaf702ec67e55798d3e35aaabbc06700c6147aabac3f708a555ce15b812f020955c60a5956f87ee147aab6c5b92ada0e946258c458bfa3112ab6c6070bfe0e94621555d8b6e16e45c68b910c062e3aaacc0ff237d4a26aac8dfb07ba384a6c2d55d25123612ab5c2bb27e555a635c861eaacf04d40968d22aacb0bdc0fe5563819a4ffaab0c0c12813020c04e4c718b6e16f4a044c6d828a147a5ccc5b70b7231c46368c66972f2e645cb555faabe346415a8d0eaabf0adc15c8d7a9b530cbc6d48334aabb08441058d76aab700dc01a8d7caab30f941f08df4aaaf06c49245555a7f2475aaa9c0c101923382002c7bb0f6e1f1c3ea8004aaa300cc01b8d1caa9f011c0218cf0aa9b534c351553387da54caaa5cd1f09923422aa4c07900f60cdaa48c6632921304e2d18764973317f45cc4c0d982630342fe8c16aa8f0c745aa4ca58b6e16e4115862500f20cda651cca31942181c6524ca38bfe180c65155458b82359aaa1c6e90dea13ec22184f8aa83389470e873d1b9954fe1fd8624aa5754f4a958d6caa7b162c2c48e0caa7737f425c8e1caa73359c25c8d6caa6f16dc2dd83b0aa6b20a43dc55338b7216ec26d83d0aa6344a419e552f9c3a38542c68d72aa5b0b94696552b8b0e35aa8ffc03b23fd54a66c28d2705723722a93c3f1076154964679129067d548e6e483891b5d54863fb87acaa3f1c3c2e082bc9c2f35846ad82b91a15381e6b98dcd071236c26a0ce071c2e13246a05399843607ea8ffc0ef011246fa8c1c79523ed)))) (q (q (ReplayFast.packedGroup 6 0x1324834844f05fd0c0e18383331e1603bc7d68195032e0c0a199d1a106663f64183859f001a1fee03b8073035d1f8e05c809e860f0ccc7ec906b060e04ac836800d00f601dcae3851e88b719dc2eb430788b63c2c183906701de3eb4006807300f600840148d9d1b3e06540cb8ebd20de419405a845128650c1e3fd845b1e1603bc7d6804500b2038401b83070fc64b0408947fb88b63c2c1998fd9018a575a28bc3952bb9116e0198045001a016401485170fe2116c18387bd20ce0f94838821f044a08ac81d902320aa06c415c81cd0b7e0be222dc3331fb2031472395e50a2e21043fd80bf1d7a015c006807300b200848b680b520ca41a4121826108b6577481d800f03c9145e006807300f600840148d9d1b3e1f8c28b80bf1d7a02d434d84bb20ce4194a19c25f22ed145e070811300664b047d680fd01f6145a960c045001a01cc02c8021032a45b475e9069016a0f5caf6845a8a2f0384089810100660ccc7ec8045021a016401480ff0a2e1eec3e3884b25823af4a05c16b1c8e107c040809ea5830ccc7ec810d001a01cc01080b520ca0984960915b0af2119c0b5841f1c8d116e08683c32baa40ec96085e1045641c2199c045021a0034039805901c200a409381891f5a03f407d80ef1e1600cc199906b0192145c3de87ad0fc620f408981912bd641bc8328ebd25fe0984227903b258241a4115845b078517be0d881e488b717848384307806e0f743de400d801a03bc0768fad1ed2116c18345e987da01f228bc3d307ca0f5c83890691b3a367c1ee83e320ce17a4836445b801a050422d85172b7d17a6a0e85e90df5145e0778fad01da3da406782fe88b717bc835800d004e0f4c22d906d07f60fb41f9907120d2419c1ca810702ea578472387c7083e20ec28b83a688b700340768f6901de3eb422d906922db065c8b6445b801a03b47b4812b07a617bc83580e1004e132422d906707ea41c4a05883d0fbe044c17194330785116e0768f6909920f4c1ca845b28171f0caf045ef801a05042f7940b20da12d483356058106580e04f96018f9a57fe4278466abf7166c0d755f18b3206baaf7c2af065d0036006943d20d957b6423805eaba70fc4a57c42b075950ce2ef85e12be117ae20b809e8a2f16fc2e081db204513ce221844f20d602fc75e400d89e63f64006906907da17ac7b4813f2b7e145caf645eb8bd641a23e0c28b0f81145e0668fd9089e41bc0c88f6901ea05f2006c4f31fb2003483583f70a2e3da409f95ef2b7d145e2798fd9001a41ac199c1912bd60c0e181906e801b0ccc00690711e1600cc02c84f31fb203241ed804901c21ef43ec8105055e145c7b487ad0fee06240c895eb1f5a41bc75e906502b250cc1be837f05c6090c130903b0bc207aaa19c783234e4afa28bc4f301ea0602279c333001a41c47858059003600540a485ef20d60f9428b8f69008a52bc837859509e656a403e8e47016e033c2e58ebd0f9e507c0ca82431f5a419405b8149006603840ac943305c60de2a57d4af20d2145c7b48045001a41c42f7906b07ca05241998059099a574c1f99067072a0ef441e85cb1c8e065caf255d38036005403e80cf2ba552be28b8f690292006c00a83ed00fa033c75e92d3033641ba969c3ed0292136c96945178292006c00a94af20d20fb4271807d035a145aa57c0f51f5a0034838814906663c2c01980590036005401484bb20ce0fccad4807d1c8e02dc041944f0f8e027ca1cc41707594fc604180c524ca578a199cf0b02460494098812f1ed241b482a8333287117be1fb85ee866700a46ce8d9f07e657eca4383b10a361c5c08b833289e70fcca1c400d9e16006c00693f1025a04c47ec84f320d94fc600694af20463c2c00d8015287a41b41fd84f31fb24fc403e80cd2bd94fc600d84f31fb20fec02c80e1004e04fc0a58f6920aa0ae408287d30fb21fdc3f885eb20d241949f895ff05c607e413095ecabff038408287d30fbe044c26084cd257e41bc2c984fca7e340ec96093f0a87b12dc7855421804202a29e4c6af0c5100367238f0b001a468625b906c801b3c2c01483fb0976419ca0e83b1075a16fc20b83fb295e408c785805901c236746cf95ff1ed20494006814902963f6482a80c1284100367858d9f1b3a0fecaff8f69024a105ca5790230042006c00a80272b7e146c28f80b72586121c835800d0df603eca1e8fad20aa020c9e49598801b13047858f69024a0114a57803300b2009c37684e10e6a1ce416f906903fa46841eb92c1001957fe09f95fda90e57ee272851aab83052428f44f387f613caa57cf0b005250a4a1cc4bb20cd17be0a480dd2b7d17ae0c8906f089e57b222dc83d07790c0e2238ebc85a3044c22d83c080b3016482a821720e2083c81182092076080c0138d9d1b3e0b44a1c85eb03fa0c0c83242d185a2016482a820f2046009c10181d689e70524ad442d180b241541079023041240ec10182a322490b0e01381f903f60aa4a57405d8ba2189202cc05d040600a42f782a300b20b0c78584f305be50a416844f385863c2c02c85ef00ba080c014871705f20b4683384b92bf241b2161c0590bde0a8c02e8203004e36746cf80f305a2570437d903b0bd607f202cc02700ba0b0c279820320e2082c81d81fd0e5e17bc15180590dd6084481182cd01fe05641be9064a343) (q (ReplayFast.packedGroup 6 0xb5ab0acda905b10e76015839d2c2958de37a865ea2af0424243c48722ad589eb13875cac6b526438d83832c6158ce346856508b158c6303962fa34a174ab16c671112a1b743b3562b845618a2a4cc6810cc6174c3039498ac534ec4329960cac4f489c8d652258d2a51240fb85fb244958961af875d117e451c39391ad0c724c8aafec8bf0c7257f231bc55f02ae1ddc3ba86390c6e1b4c8be51a38eba468c44956238e1e181cb0554df893a537ab10c2a506ad44463b5864b22215356a6a86a2ac274fe42e95323a64646da92fc48b24bd582e18c87210e814e063ac938082cb1d640b255b78cb2584aa74c6652c15123601f848c8013031400440a1840a02829f7c1432b6d4db638d936ca59304d49f752c58eb24b12430c051259118fe39394e88b9b199443042c3a3960b0a269c50509a515462a885cc867718fc19d546f845651baa2cc3fb28b11b4631a86d0a6ef1cb49bb48278abe209a892c219224958563489614ac3f1a048ee4d59809a3562accc12f2b310efe1f083bea72f16dc9cb556b840a55aaa39c22b28e54bde38e92f6ac3b0fcc28d55e181ae578202ec22500b9076e11281daa88b0db4a22484186d22102a1bc225286d570e0a495c2ac3704e4ae655af8b2256baacdc7312b354fce10293f2a947198ca515471828651c2a47c0f7291d533633794cca7bf1cdc9ef541f8172507ab0cc22103b1504e09e9412a71b19949c653958cca4e5245dc7231175228610d88a0912b1a2c44a51ab8ea246aa445c39b111522ce39988b2ab430334ad054ad843252b216ac04305a951ee1f4947aac2f0fcca9b48038e5e200a8bfc03d22fd53a6a7491acac2b1cbc98b561389e6025c0b3560786ba09ccb035611831e0644764560f86c609cc8ec944aac1b0dcca68516d854645b2b05d32323b9582618e8740a19f1c148675607a96a567aafed14706794c1e30d9306abdb18ac3199414abd71cdc2fc55e587f6147a907d10903ee483a920c227248157861108286abbb08a431455d79146204c173519985e24662aeac3ad08b60ec2ae3c3f70a3554d61b8827eaa3719e43b6405d87ea0172a57c7350bed51e6022812b0f754df60eb937d03b150fe03d807504fe1a3c143543d8c961162a1dc69b08ad4fae1fa93ea83b717440ed448d890a1234a1f83aca86704dc3dd541d81a24bfaa05c6530cba117299fc7c5060d4b0612f865e8857036421551538452454a93fc0972343025432f516d854200b2838c02b03b141a634684050ce6197a0b1c1630059356609d8d58a0cf1cc493f503b8eb24cfa6cfc15d02b246fa51bc673080a4ab443ac25901a2024a430c2730d450926341824890bb19d451b4841a3221c54414c64d0ed91ea6467912926c9118e2b08462886710cc21b867728f5185615292ec8c2747e443a858e8a2f12742b8852c88c7224c89984298fd223521dec67304521aec904843085ff13bc08d4009801256f2116c13d05e604620e6c7bd10c2143a02dc45523ea57a4202869308b1003e1d695e90732114a006c00d00f601dc00784c100b62102007c00f20da016e17f8f6901da50f202cc66f0bad003e007906905fe54747b4400f85fe3da4006807700f600a46ce8d9f001e0f641ea83db20da419c838941d2bf9003e17f8f6901da3c2c006822d2076087482a821920460ae402d80f51f5a01ec02c80292b321f4c3ec883d0fe20ef4007839508520732116c04900b60bfc7b480ed1e1600cc006807700e6016407080210f523af405a824322da4154116844720d6145c811822520e217841e1883f108a20f43ea87fd105221743d6810503d60c641718615023e118c26f850f20d9145e3d48ebd001a08b4223906b22da415402d82ff1ed203b4785807b01c200a415c81050fa61f6441e87f10a2e561c214d0670b7e0ec2116d16d20aa016c17f8f6901da3c2c07a8fad001a08b411290232b320034116822520460bfc7b480ed1e1645b482a82b90f523af40398021016a1a6c1db807b005236746cf87d30fb220f43f883bd2b0e0e542df906720ca0ebc12f84050852114a116d16d20aa1ea475e800d00e6008405a824303c2016c17f8f6901da3c2c02c80e1004e41c411685e1078620fc42287d50ffa20a40f58105055e0c6430985bf03b945b63d48ebd0042003403980b504860164111822b204641c40d894789fb306347d647a985fe3da4024805b01da3c2c019800d00ee01cc02c87a9001e0ef441e87ad017602fc7ec906b096e41b42cf81ae8f53012402d82ff1ed203b4785803301ea3eb400680590f520f0c1de85e1072a41c483382250456408c82a916d0f7a1f64acc516d801a01cc01080bf017241ac723842b885602a23d4c2ff1ed203d47d680850092016c0768f0b0066003403d805901c200a441f883d0f521eb41ca80bf0172419c83594af1c8d016e17f8f6901da3c2c07a8fad001a01dc039807b00b2008402d8131025e41b482a821d2a36088c115903b20d2408c83881b10a36130426f906f0606066475e4303816a090ca3c42ff801a01dc03d830309820bfc095884085ff0c0c006807b098201dc17f88418a3641b23f1d5350c2513ce07e943a85ff0c0c02280590992131c834906f09e6113c2218ebd20d60f8c17f8fad01de3c2c01987bb0f8e57aca058fd88667107c183c0810fc50bfe18184c720de) (ReplayFast.packedGroup 6 0x1e5c3aa92cd23420e14b4987830efa1e049cb8acd080a5ae4b6892ff015e16dc38b84f302cd4e5e29e8aeaa3431e5c5758799259a1d54b6796cb06f21df43c096d3272e16dc38b867701fa56dc8d08166ad971e5c82b96932d96164c2b590770a0a2b72b69c7830f025b46239840508a65ae4a3d92ff014e10eab67c7972d9b14f456656cba0f206447b580f5027a463cad256c9874a21f2b63c1f32d695b0632586c2a2df19cc8b756a3ad461d0a9d2c72127495ad639a927cad5301dc038827e9eab035c054433186621e643cd8b168cf7089c13f43318cf60cc2758cf5f03363ac2753cea71eaa066c7fd568f870e3a02b08c0f504593df625b84bb21453b46762818f1ee13a067688f7d03263a02768c191031e3b427b3cf672c2159de78984b51e2d58467f78f5303363a929e0c1e1251d3d9eb088f75032639fa788cf9d1fde065c7a9467b8f2e19ec13692cd06ea1a64788856d220d3c461ba823927161a643cb832f2cbe3d9c78891e70f26427c0b687311fce14640c88f709e23166cb5496a702e23c427b3c37523d64f047da859b0ad60ab47f381211e1b06247b8467b8f2e3c3433d837504721a649c58f67220a4844b3b965f054a1ccc883830d0ad64edab3bc15906ea08e49c591050216484434c8f112d521e4c39896772d1d5aa62c9968f896e42727b3c37504724e2c34c87971ece185488381710b265a3a7b3c32f2cbe415a33dcf0d02ba05643ac96c106920d341b9834f0cf61e5cb5d467b8f2e1e0c3be878105023d9c197822d2c725ab497f96a92d6a16842d1816b26a2019410e8223237e457c0e18717005a470433d805b087519ee33d840d0cbd5ad68b28f5103363a8ab54d6b7032239f60c98e7c9ecf417cb548f672d6a066c7eb8ebb035a4bfab54d58b023204e4b5456c19e1a5b04b62c7332d8715b4ad256c185025a4c2b69079107214640c88f6aad7b078c43c4fd99d7e063c7b54f0d8f2e3c341ba91eb27864f049c48593055a0cbcb2f909d20ae441425b810b1e213c363cb8f0d0f060dccb6096af1fb15ab6039807106693f663cb8f0d0f060dccb60878105021d64b5e829f06ae193432b865d2d5a3f64b6381811f3645940838109032e04647a84fd9870a3f62b56c7970f065af43c082812d5a5b0cb6296c78b4606b40498458ad8b06047cd9165020e065c1168f50ad8706840c08107021208b419a807301265adc0c681911e795ab67d5905f2d5a06647eb8ebb035a024ab60c28106ce0cbcb2f8fab20be5af4a73852f094a0484b5fc1971ecd5af6b2f832f0502417c7d5852315d5597eb2f8b9d062e2f6ab2fc31d2cbd5aee589831d154d3c361408faf271215b483c8197031a3dac8cf8f0cad7311cc22c56b7a0be3b04116818f1ed95ad682f81911ecd5ace1ba96b184720d52b57c52f0a621be432e83569fb33f6483756ad9f56063482f4cc18e2e44c265bccc5196e17fc66056ab8c0e330a217c6eb0a69109e213842f0cbd4f061ba93c0a94b198ca5256a9a0ba12dc78456a7a11a415c1c38fe6ad4b1c84707963ead470ba440888ac90fb198c30394a310fa1a8a198c3310f395a7e32296818ca210c21ccc39907650cc6b408330ad3b089c19a489b8cf252aa198c33106d60584576889b0e2a546ca01c53d159d226e58a8b111606181c331870d15260c84b4e861517ba29ec34186a3113621c44398899a94612d43a4433186d65a7c1b59403160624bc4968b1115262c548e38aed2d3a0a9430a835714f608bc3268bdd0d061d3c30386630b621a8c44d889910e20cc4a5183ff074652ac567569d960616c4b4e8b14ad430fd4314569d95525a74390828b2cc55a7e14f8715105320a41ab569d96062c4458a963f15515a6e34186a2ad330c84b1f828b115e202415f5681ad0221743ce569783a60b62898c6770baa44c42eb461586e21852b4ac39907594cf699e8352ad273f6c0b48f0cad2357fc02f4f0d9e1a3f6c25b85a120ed5a3e78684b720ed5a3638f85050e855a2e2fd81c50bad2f76b398b108fc70f943f14b5b96b62e7c18b8bdcad130514085568780a20f340165685843a07eab41c07b0a355a061b5879cacff117c21d530d8ca6195c32e930cacfb04fc08d548383ee520ab3bd1052cee146ab3dc229050d4eee39b93baac6f58dc2964cb58c0632d2b3cc69503e6070ca5f85f2812f025c0448436acef01d490f4b5b86420c745ad485190a21cfab3ac0df050d59ce1398a7aace346a427f41ed83da5454b37c6270bad5446a8886270ba959b628d813f02960c22b35d65900f60fd40eb85d6acd35344329910690f31c7433f86030bca21e43a056678ace2302004c41f00115996a699608acc722bcb30c74f092a228ab2fc32116b15976a69873eacb70cd416e51c581a20a1a885d10b238a0d62898c1d3226159662ee951103ad47c62b091f0acaf157c3ba481784560fbc314424785ce091c4008816acab04f408d565383ee1cdca24830b2ca317ec18a8740ac9f08e48c8564d84e65262b25c7072c8a534cb1f56498522055c24b914f26c9591e2b592dcac8b181c2e656438e4e444c8a391b70c7246b20b2c4090ce60592b20c23703e2070ab1fc6072c11173634185ccac7b104c4bc852f0a62129420ac415005958ee0fa81c28827128c209852cac131c84b045639807a01b401d806b066a))) (q (ReplayFast.packedGroup 6 0xd74b6a838b219e20bc3199530a9b300ac1d49658a6c34844ac2833725ea520c09e823b046e4eec154802ca39f1c0c8e750cf871620cc417887f2252536435148998d36103c2b2963d046e58da437ca930642581c53d480f83160e3a2fbc7370bed16d6381968c8397025c34e879d2ce619e4b4c833102061d4c5ee8a93113216fc1ae828d06421a745ee96d5082e09d43a887030af2203c576854b29be21bc56f87ef09261c7c3a088af1012228c86785b50395203e34e8bdd2daa0c84146835d101e208c2db94ab0d360ea41d59177045e4d82407c703101d4d861ae9116a20f1c0c9b0489986421a743ce86792dae52aa406c703101a0afc25b84bb220e1d22406c7031019203e4058873057e12dc3a4480d901a203c93988b91131485634d9214adcb0e94a515673ad320cc40818097159e59ccb68c53d15d959ce549835d051a0c84b3996d50e065b940e282bd100e203c8a388b90e921d0428296d115be053ca7356e58d3a1e7456796d515260c84b728b030cea1c4c2eb85dd07ea4cdc89656e58e060e94a519273225e22d456f871f0e815b8e1ae90ceadc307dc18556df829e14c2b6ec73703ee0c3ab6dc5650a61205ea24881722115b6633c9444adaf0e8c581947b294644249398b0b116a4bdab6ac5fb0c065b4ea248b0aada31b5419f5699812e1a743ce871506da5a62b67c4730aca5aee34d845289631c0c2eb82dd0bf6040425856998e06546c42e8acf160614f430383a515da528c939912f116a2b7c8e7c71f239d5a4e03c885180ee18a2258c851097d040e04b8aa9012e0c74b6784b106b60cc454996930676053c41191ad020612542498aed29ce2b7a198c09706622af2258d6cf012e1a743ce870306625aec3898abd15262c0c1ae83c709625a62b67c0970d3a1e7438a836d2d755b3631d9258ad934414b4e56bbaa362174567915716055ae641181032359553633186072a9a588ab5bd51d08a95a8e0f08315061552d61188273296a0cf29b0c5b30e3a59826dac6910e5e17ca057c6972759025e19880970f2e2c4c3cb836f26c202bc3a8828d06ba36d4acf93c714f2055ca6b8aeb154e159c7d74db586421c0c3cc87971046451c405882d057e0e2c9668db51f5e0ddc2c984b7217136d6190832f1b6a4e5c3908aa6a6c31e5c548486d81de042a19dc35d299e0e2c13b9607051a1c0c436410386ba533c1c582772d261c84b03828d0ea21c0c31e833b0db64d8440988af101e040ab49d60706ba0a3438194cf26ca0e2c411827710db202c40a8873219e040e15f81030c0921a63a8886910da4964465965d8c7a0d12a6bc35d051a0c843818721299e0e340c482e9102620648948809117246b415f8743095a0ceaa67c72106ba0a341908751106220bc9cb91290c7a46b29cbc70329ad181639096090c0a4a3a7d8c11b061d21de1f983ac812f1e5c198809716261e641408fb10f321e5c587879905021e5c55d9397154e1e643cb96a32cba537c43b539785025a4c9cb94cf0ace104a0d1c1a328fb06943dd947cacef159cb1e4f7d9efa59da911c56724454eb620296b8812f4eb404b83310f2e02bc5898fb10f321e5cb498aa72d475a8c58756a583220e32b51c2490e061a643aa8aeb2cba1254398856b078e1e4c58085b70cee5a5e20292c12d715a4e9cb94e72cb94eb604b8331275956dea2a9364a75b1e5c05793ad2b6e159ca6f8faf162659768b1870315ba2a9cb5d850502220a44b5155b78f2e2c4c3cc8797161e4eb405788778e061e5c575849510ee3ec4553487795d61a643aa82e3078e2c042db87170cee4dd43bd87310efa146456e855d10ed4eb63cc8797275a2c4c2b38faf08262c3ca67c70302be24ac4938acd154e5aec4bc916d22ae08dc58081d3038607840f9887916114e5eb668aeaa6eb56dc279865f0476059a8abc703074a58fc883d4a129453ec62b68faf8d320ddc88343c78b621d4414896a4812f0cc404b80af22ae09243cc8797259a1e5c57581571f5e1e0c3c08fb108e610142ae84532d722b741e384332357029c05280b4a2af4eb4898c5671b57103c298464383c217ca124c5672a1502be3cb8aba812f0cc43cb8b130f2e1e6404b80af14f2159c1248b0e883317ec8984249a6761244a6f92cd029e2aec11884190c860d044128823228e200442b882d04920e3c56e8193031e223638f93748c8719dc99d86f90dc6537c209815f02b60d6c446892b124e56144bc913103a657dc8af82df22ae169a20cc231259a10641a0882510fe533a20cd2cd0e0645ec58094cf0e3e1414303965c815f1e643cb92cd012e29e43cc8797272e2c3c2b38413029e1a0c55d8751046202bc18a888d068220944659147100221fc4168249071e2b340c986671b561064321488d8e2e057c1ad892b124e25e48b69696815f08c43a886830e2e16dc0ad8703029e2b340578667068a46ac36b86d5154e52cc24e8add0a0a1d0c45a887f111a106620c86a4a72f1e643cb8b0f0d062b34b648b00815f09cc4129147100220b412483910156064cb5b9078812f1e5c3cc80af275a2bac966939707165a4c2db87170cee025ab65c4732881025e3aa96bb0e6613cc0b38473012d5a4e34b856d2da1533e5878a7916021a0c33194cea72f20bc8949396a75b1e5cb678aeaa72f2aec9d68a78a34300a40b340af8f32) (q (ReplayFast.packedGroup 6 0x128407f55cd8c2e51229cec5b3273954c608187992dda2bb2a00c68f07014e5639c92c4a71b152429f8c34a6bb0d7c3a582910e5a18bc3da875ca63f11cc2d352f38d2617c236bc63d0dae0cf2911c35f0e121d2c5548adf052246b4249872d0c7a49628d9c039007605fa62bc29f25e52efe1f287ba96331b8c2994aa18bf60e8c2ea46a187ca119a2edc5fd1615096e1b38a928207025c3ad879d012e096c0818b0d0ada1a847d78a750d421cccb61853f06be1e042ed88bf228e5a340a78dab15cd176e1af87552b3a1984550882310e6176c9ca938d1232246c2db840929be4cecb1e865f15b21b8c0dc935d239d2a861af968d029e176c124938c8d432a8c2e7c35f0b9e46cc319959c8b9f0d7c384831d0e420a448d691b310465674439862f09521d0a081c09704b6173c2b681030a7e3ebc384835f0cca1d7446487b3117e451c46386a1166e203c7d7862106811a86400880282071c241af86650eba22fc8a388c50d4215ac2b381030a7e2f0a081c35f0e121d2c14891ad0c7a14fc62b849302051a863508aa4901f053c6d546a18a7e1c241af86650eba22fc8a39365029e36ac57446058e7e12aca5145cf8c0a1cccb61860504b6025c3c1878106ee1ccc1af87090cca1d744628873117e451c46487b3118e2004401853f0d421ffc2e788df14da29a4a6f967714d607d49b791ce8b9f1ccc3ff870906be19943ae88bf0a7e231c400914711921ecc4018377118a21cc93987552dca203c55085f30bf6473c46f963d054e16e45388a6b093a493c37d865d0b9e58ea550c37703ea237cb3b480f86be19943ae88c7100222fc8a388c90f66200c53646a18e120d7c332875d117e231c400914711921ecc4018579118a2054460887f110e1d2c2a486a114e51ffe02780510bf11a8643985b30cfe180c38e96ef0bca178c35186a10e7e0c8c1ec82770952496414b81e52bfe1ffa401c2730d065a3440794008c0b096c04b931f0a7e15b41af87090cca1d744628815117e451c46487b31182231c43f8803154218145df4aa190060d7c38486650eba231440a8873117e451c46487b31182231c4439223029e5a3458c8aa0a63f025c12d87830efa1e04384835f0cca1d74463853f06720de412191b3118a21cc4438a9b163223ac4768aa12c7a07cc2f985fb239e44bc54c51b391921ecc45f9147118a2054460c31d0e420a449b295310719096e12d8ab704b6025c46096670bb5462e18e85b4a2630c842da49358b6a2b62460c7830bb605846d545db8a7e2b9a20cc72105164e5a12dc09704b62ae420c85cd82c244c220cc53f15d1096e04b86652dda106418a831d0bb6230412d88c72b3a0d6c557856729be4cec37186f90dd62a549f292a311e60b6416d963d021257340db830e84b7221c55785672676542c37c86eb0dea2a5412d8803061607842f28ab484b710243aa87812de621fcb2285cd0bf624d42f9825b23662aca49ac5cd0c062ad2460c31d0cca2304463959d263e0e143c1859b0b2615ac2b390010a0a2b42460c5db1182462a47dc1b703f5179633f86030e3a1792460c5672df5176eb7f831d0642199447d88c72316159c2ed893511812c6633f86030e3a178c39f91cf076e14042698a991f5e29aa49ac37506e624d458c893329e70d9c9a245dba316159c43f831d06420c54b2285cd0c06176c4018aa10e660a941869507275e194492795ab29e5176e43f85cd0bf6090c3be878106e62a842f985f1153e29f4a5685daa3170c742b6918aa9e7090c13985cd05021cf483b518b90fe18148c588032d8a2efa8c5c3731535181630185cd14da3ebc54d44d38e6253ca20cd6ed012e5bdc3028aaf29be106446288730b6a2ab220cc56726761294371950b29be1024332959d27ca4a8c4798aad0b6a057c45a887f09a65bccb2285cd08322aca269c11109a60edc34b847308a518162b6860523154c7eb34959ca317199438496692de21d72302c6050a9a15ac2b38ad126ee462c2da46058e421994384931f2c962314464880b102a21cc3d987430a1a5be41ad838b04ee1814b7d83671509592eace835b2df14c7e17182432c965af4b32960f0bf64c7cb7dc1612a154c7e5728ae3150a1a4439785f30cee1c5c98f56f1918a232443987b32dde59a41c582732de20dcc40196faacd30d6cb348a9b11d623b49a248fb8a9223eab7bd6f7012e5bfe2a48aaa8c0b0a2c30282bcadfb152456056f7adda5bdc04b56fb91822b92a90c2e905d60a4c023952103cd5be68f388e111be4d1453656f78cca152447d88c510e616d45608abf2deb0584a7348fbab3a0d6c47b88fb268a2b02b32d6650b995bce5338faf15295bc65328aa10e5e4e4a41dc0e502090e9e425883b074d5bbe301871d0e81176eaf487170bb55bb629f8096a75f0a941b993af2a0d5bae1b996c4acd30dccb3456e98642583ab73c32107155b6ea3d845280231ff400856d7829e5b3ab6ac1c52c830a9cb2056cf881e5b6a11dc23b046e00b2081c72d24b1025e081809716295a6620496cead1b08c41a053078e2e4c1a258c717096159ce169817eaa63062417451258e06202c43982bf096e1d0a867d12505ad072e24e86fa829b0cac08481150a260532081c0970206072c437c79b16210cc60c4838c8397025c58b4103ad320cc40818097039621bc5498321051a) (ReplayFast.packedGroup 6 0x584886566591625992b8ec57123e55c46b88971aacc7598cb8dd4972e2e13f4b8d971d2e4a0cbcaa390b30a0a5c9e29f8c52ae4b525cb8b971b2e3a19cc345847525561afc1148ab1241e13f454e8ad32d520c74282833521655c8e2828ad2ae43141486f571fa1963b4c0cd8f7eae3b1a2c9d8853f17f1481e23a9206ae37525c339868b2d7222c4b8cc47525561afc11493e7014e09fab8bd497250d5c5619084930e3e16d44579713a2521d441ae828d0daf1b5c45154978f2a525c57b55018c2e1b0aa4bc68b292e5c4cb3284090ce654045585713a92e5c46b889664a73f0c849cf85b516595c46b0385cf15395c3e569970da2622a1ab85c363150d5bee8a3853f16ee4e7c59856b98a7e173c5dd569b97e244c45af5663acc659969f3857323564ab29bac87310ae14149ba56638812145c38196672c0e2ac45698a9d09264d72b03c5731f5d534e2049137242e533e25184a5047708ec32f54978f2a52329bad3750b694f9e339847528814dd618a949709a14d8605380a5016a115a907c29f06ce4f028c6c475080a10d25d1c10d174541ee1f883b498fb06a47fc4bc984e629ba5d1c31523192cee408882c8baf599456141ed812e5bec0f6833b86762bca1a0cafd0bfe2c1219dc53715cd07b63d28679288a0d0438994d910ba0d6c1b5833b17462f2428587330eaa2cec190960718fa3ebc1bb8537120e175c0f64c7d8a6e29b25e4c537155d2e8e3d28679288a0d04389885d06b60dac19d94d9150e0c845e496070e6616dc3aa8ae114de242c34c83770bae2e8a0f6d09d0b6e13f4b5c84df09b60a9c18491092cd607b22ebd6f32b0a55249b083370bae04f4a8a81d7054e0c4a5e4c7a506822c8442e4ba3a6ea055c7da4b3389e649fc0b3433b86762cec599853706422a6ca67929096670c8428587030a6e2e8caa6938496375c3c9c244afabca4ea219dd547150e2b8424a8ab106762a721a0cb33177a1e941a08b331636181c29b84af0cf251145424b1b96362ef629b8ae2974f0dac30a4b1b8a161c0c3038663174e0c843a488b50a6e21fcb4d8a6d163618545574ba78cf2511459dc53715092cce57787a506820f1c30384af0e7719e4a228a86878f19e4a2283c715de0c8439986790e06181c39d88b5239e5bbc5998faf06ee2c843b686150dca2fc49078c0296671c0c30383210e7622d43a48a6f04e61a0c25a887c8e77198c43f969b14de1cec590c36b15611cee30a8ab0878f2d7c4b58b8512d20dac30a960d27220dcc303876d163a197411e823f02b21b8c1398683050200b443e83a320f60e841e5861e86831e9433c944506821cec2858537078e2ef45a98607095f0d74146832110190f1e5718703270a22d493983c7095e528a39dd547153a1cec24a8ae08e771c0c1e3833b17090d063d286790e061cec285853706821db458dc36b155d0d0633c94450dca1d7c1a093c1155d0d061a08bbd163e2d4c303866306421d24a69969a86830c749c288b5117221fc3d98b1b06822ccc13993e686830d045364b1b96f22c6c303970a90a357941fd88508e7719e4a22824717f231f45bb8bbb06d60d043b68b310dca4f02123c679288a1c0c3a78495164218b41b5876d0dba1b949e082468c5b1c0c5af8c01174a588c14585b10e42598a123c247153a582445a88ad10fe5c3431694ba848f551c2fd86070c061cec5e48b3b170a328414582730d061a442f981e12bae18f41234b21aa8e2e9c1b5876d0dba1b949e08b20974f2d7c6008ba5174e16c4b87d4bb11594f061ba92ec9643551c9e08749116a22b443f970d0c5a52ec5e4970b164152ee39094ba8c5b16c4316969b16755c3658e8b852e17198cb4d53c18bf6181c3018bc9170a328439093850d2222b42f9881127815c263a882910e42383c9c25707853a042419582daae0b1a442f857038e3e383c8e7569b84e65a6ab80c3f3076951561ae832128aa567ab7fc83125215bee04b96ecadef09ccb7b56f98642581ab5cd18909f90cee1ae833b2d715bb6b7685432de15bde34186a4ade700fc01e85dcade314f457056ed958614dc56056c586d62172b32ca9d22ae2bba5d3c7490e86181c3908ba6aa9b22e43d99290aa8f0c84aa355318bf64ea29c2c7212709488e6028ba522ae3002768d54925f127fe7b3878309633b447f3434184e61a0caa64103ab163d9a04bc09702061e6458a4097aa62040c3cc80972cca5bb42e784850ce6102421b8431253e537c1af8757014a12c43479223118a22fc4399147068244dc90b86f90dd6128c252916f046e00b4026804f133e27fc18783150b690d061af814f02b61d5c1a0892f045e46fc8b752238d1e1d5c952892f160616dc1d4916f046e5bca258d4df06722b7c24985050e3e12c446288bf10ae21cc8a385b5062a5b14a8591370a9a1be437584d106fe04341869222ad8b0d7c0a796c489631c7c282849307460d7c384959d254a24bc53d8b03075218bc144828d15265bc418a84b103a65bce4bc802d094a44dab78c71f0a0a124c2da88af115a22e489488550f665a341c6814f0312542c2a684d0911b124c44656ed82061e645678549012d5b16b468a7aacef102421b56698bf6473aa80c75702c208e4a80566782c208e462b566582061e64a988abd2c970584b67564582c20d9c0c1563b8e7e12d42e155ff822e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c862b08ad2946f5924b5e862d0a9a28dc0a79710946f091c38d877511a221cc42b829d0f3e592427e913709221bacb888a3715a6141426885b5021a0c541878261032a3b8a51bc71b26ea2b4a316c2470f3e15dc62f8b21190228dc316837e9903320465581570abe5c2ab8bc6810cca4c8ab89c607294612d439f5649a25e5922b88caf715625c2e1af8820adf71e8c9035649ad7a523438d96492df60dac42e8ae1150e0c84381965711a221cc3a085fb15de4bdc9d48af098031c6c38196312622300239dd6650e755beeb2496bd2dd32ac4b328a86ad7b091c57c56658e361d34b3246db90465af2368c6d10db6496446596bd91a2536ab34d1d7220e233ab32c321051a0d74b3293970da318f4368566586ba0c84411883111a24f1c1c6818d2779598e41193c6ac935b64a4656378a7e2dda590c24716423214658871b0d020cec4134b218d3a2c82aeac3670c29525e29f8c8696430d7c59088bf222614fc2e98c86a79b3b4c0c98ffca7975c2c57b539f8d1e47b28b1d0c9218212e47934def87ea54da62fcbf90a7e30225c3c3f30a3d2cb610d827e963b06647694a378d1a37c46f78a1f946e4aaa3a2c673007e00e48c6423b89f213dc37886f50942127c028823a8c5b4aac12a92ac86770d7c57b4247965a1d1419d8a1f0c5a458c58e84fd2a8e0cbc1238703170e124c2828dc71b86317c9b7c36b02c220da6f1c7550d3247b262fcb5f16362e92596c33b143e18b4592c4fd15a61d44aa3832f0e06124c282871f0b6a370c457970911460a345aa4b1d89fa551c19787a51b9e372c859850516e22ed4b248c60943f0cec50f824708121d1458e8517164a22c498886790ed60d6c96886e30a66053c59684fd170e14145e48de2965b13f43818751165a124c282871f2e36386c411887324b2473c146860717092c96592824724760dcc5584b8797e2279c4f4944c965b2dc4b7c8b2c964b2c9412384090676287c3a28b1d0a2e2b4c19c86790eaa48ec3c187810a5a14c420996370dc6053c0af876d02e60d6c21c84372e3609041f88823037257544399668964b581c1234b1d8f4a22c428b8b1d164a05849e54b2596be3024b748b24963b525c1af86652b3a231c46288bf1192200443991470f664e7c4018b1c943f0cec3a28b87064218b462f8a1f144322bc2da4a1f8e8a091c9b78a21143e4f34602944d86d64d129e6c7450c5a317c38f849306762e1c3819712a6df1ccc3d283c68c5b2eec123433b8e8a5b643d28247067618b45dd923b26de05841b391372a1658e448594eea6df13f45f88ba50a0a0c74088971121652f2e0b093889777102428b489580ea513219dc2470676102428b862d09fa1c0c56984930a0a386cb848a9c90ab3b8c0c78f948c5b091c19d8733078f15cc918433b8e8a5b643d242478ede1d140f6889510aa0f1c5dd93cd092a1d3caa3832f0e060cec6e5862d1796091c5c48b3d179a5af4390828b2976575c65388ad03c21a44b04872f26dd091e988824697970dd4850462d98124c443164bbbaa8e0cbc3b781ed1b962f2c29f874b2a8e2eec5bb96498e420a2ca25836329af4e5c4624bcb8e96551c5c38bcb06c610644628b20a40f19e4b9243c78ede1d140f68895240e22c419d83c718122cf41b9827324390f1e3a29311078d4f3664286792e510cee3a2833aa40f1dbc0f6853f279a2fe242ac8950ede1d140f6916310aa13f4558920f05022f24b919086a2c71d145794895a40e22543b7874503da1d5434b92872c92458c33c876b06b6535a8b1d163190959263b7874503da4a1c2028697240e22543a887550e0622c439992310a9a592433c876b0eca0d6c57086e115a612540ab865f0e3e5c6c117882322fa18ec92c828d0e7559263818c85092a5922a4bcb8919565be459e5207912a1dbc3a281ed06be2c8445f96b911625bea590d59d0a7e19946404895adb21dbc3a281ed0e06215427e8895092614145908cab1c365c245e688b1167a09cc6f1c281210d2c86282876f03da2c8445896b896430a048438bc90a7e320244acc530a7e318242ac76f0e8a07b49434745912a1a2ca4b87452cc619cc3aa8855144a289c6048161221a485c8b74895912a1d1434594972e3a13f456985052cca0cbcaa390b2912b1d143a8868b292e5c7427e96630ce61c0ca228c610926141438f9665179a0c74148811105d2204c4518de31b86504c69e47c18bf649f23a2c8952e2e598ca4b86732e521d143e0885596421daa3e0c4950e9e13f43818b891812318419088b30a0a1c7c2ae832f179a370c3e092028e8b598ca4b86730d161c0ca228c0918c222cc282871f0aba2f3418e920310aa22b49038744912b5c5ca4b86730d162b84b9588952e3159260ab87511712318459e828d06ba4f1c38f855d0462208cb66917c912b598ca4b86730eaa22c48b187650dba1b8444a92ab049a41a28b1d547065e1d4427e8703171231848b18bcd06ba14146e19648ae57598c339944515ed5ca66428bf92e4b0dac3b554d7aa8e0cbc6e58dcd06721c0c84b94d7092a055c7dc817124fe3c6c0b384bb096e00a4853970921662f341f993110761535eaa3875116ee2eec146841929ae208c19f571bad1a4f1c58e5711a8263e52b31c68b292e5c6cb8e84fd0eaa5c44b319665065e551c6e690b322de14144f389e917e2) (ReplayFast.packedGroup 6 0x4dfe24e937eac6f1b8c29655a5852214b4299854d029e56943ba46058c0a174a9bbc56126ed4ebe33793ae89a715c426955ef8a460d12a6ec60729ba528a975c70325d556968958344a29f1cd41e794f12b1613fa45ec55f0c830a443a8849502ae569429286410c76453c45e531d829e4c72ad2c29102ae21a2949c71b23f1450e8a19292aa8f1c541b49386a9f31c0c2499702a5e716e430f8e2491031cdc97942c191020b02a6dc689296b1cdc89c4aa18a0a124c381885310e62a8425f54978f2a22caa0ac68704625052550caa1239d0ac630386630e361c0c46988d10c0a49cc43985c505621d02a44c2b10b89181630385b10e361d3438188d311a249cc439860524b14e6e0ab8751273621a441196cd0a491d9e38a836d0ecd320664086510a2d4ebe30b86c0a6671a3c3ab867329a54ca633785d4a64f0ea41d04415882610542965223a226451ca6d48bb8bfe22ea902d3a9264e53c2650c607194144e638f85050926215c43984cf2652473a892c181030e02240b3508d83ae59acb374d9d86fa428262fc8d111252f3628b86512e392eae06992fe90fb52f41da83f10d85216e39886fa8baf19c43ca8764848f175c12347c1838a0af22ebc5d70f820db41b596e8848f2be4316887d02c2317c2eb836b06ce2f346ce84fd2a8e0cbc31682470a5e2eac2528ad30242216a836c03f00763df26ced1270c592f3643e862d02c215cc9d7485b822214147b948199032216a5d5cbab0a922f325f1c49d25b121f62eb835b0e062f8c43e8ab115a62a1c249871f051a1b5c457970e98a701a403581af236521f62eb824706da21f25f1d12f0c59175e31685d70f82314c5f186e5179d314e3e085d70c5a058489c96af0f0630163b486e30dca2e925f1cba50dc62f3a5d2c16106ae2e1632e8532964b1c6c5c545d79562175cb3287c10ede2f245434a6f807a00ec16f487d98a62b0a2ebc7c110fa2be45378ab1048e0d74543871510ba1db42eb867115e529be1238a6f17c62e9418e8b2510ba488a592c795170a57bc84b4a6f980a2c945378a9d15e60c7414894b4964b1a2c5924c05848e1a645928af310ba175a592c247158618b43ca8b852e3a0abc592487d8f8221f457c4bc98e2a2f3a43ec247180a2b0c6ce8ab106ba29bc543871510ba1db45778671074a2bcc3418bc910f936766028ab10c5a367427e8ad30a0a43243ca828120da2bca6ceca6f0e6612742b8918305022bccb7c8bc9150e36748464b858d161e545c2506d979241b2846c71529653f6634c8c80995715ccad24c818e6253e23e0cc530f81317e2b9862c98a7152457b4c05ac0e18b2601c3cf0e6a1a4c98b4c019fb23f6a5e7c769240a1db25dac5d310f65b925c4c61727512e168aa867116aa1d9c8608715074a2e125bbc299052e1e9c3f581c896bf15846294b55a97a0ed41f886be8f83091c561473b8ce21daa316c2472de22b0a2a8c22726a10cee19d8ab0848f2e24123936f0e75091e5c482470e765bec2a88b55048e18b45c48a9d05162be41ad86790eda217436e8ae12cd22bbc3e08af096ab32ac543473b848e2be439d966515611cee1238cab17122be439d8b5e8f8316c43e04551971215441b58551171218b46559547065e091c84b87a3211a1d4c1c08db7047241a22a8cb890c5a32acaa3832f048e1c0cb5e871b16aa2ddcb32828b17f21544b348c030e6a2ed46e58c010f8230125dac28b0e361e8c3e091250c6a23448db4b7796be2ddc14884950da12d56655862d16aa59945d24b8999564f2ca448b890c5a32ac1979547048e1e7c605909721420d2489b849d15a52e263168cab065e551c123879f18161c0c5c48bb5179d302e260850509fa42ca5e7c2470c5a302c6408bce9713317c6558b89048e525c6584cab99560d9c3168cab2666091c14f816126794cceb6c9488a65b1a3423a86c28f83125418e871b0e9a1c0cb3095d7115e07843e096088da31d343684cab8c5a091cb6c879f1956130428284fd266532aeb6c8cab0c5a1c0c9968bb5976a44bc5f84bb58e3644bc5da8c61299f0a441af9375abda5892996c2472db21e7c655871b0c5a1c0c1be8c5f1bda2b8499682912cc2233cb2b532dad722f32655c2471956302a510c493144132ae123862d179e5b64640c5cf1961154638d969b0aa24cb2510ca210daf1d4489486d697135994b1b8b8897171a1c8db4b71a42e533c2994a37917e444c2e94a2b8e6e49f2316c62d2c922b4c2b09649145618b46408ad28c5b28ac316964909fa091c6318b8b0a0a0c8451b8c63240e4dbc3d18577190e157486d80b3216128de1238a3694575b64316c2472c9218b45158b7115a61584640c71b0eea2344439970c96e31e7c27e8c6319622e2c282832106c6437c85990c9281e456c179834920363e540c48fc4945718b4123879f2c9228ac5b884050ac2141424983670c2a1c6c15284fd0eea4404468857710ae21cc0b088c3099e13442da91cf226e51fc32983b7021a0c542fd86e30dd617c418782d9043207ea5b8c9e713d23184a7997269457091c3cf84fd145628a4631850529e6318c2bb8c870aba4402316c2470f3e592427e862d146e2dc4282836f279643225b8cb712cca2fc251bc70318c6302cb8a8b8a8c5b091c3cf964909fa18b41bf972321bd18b6b2496bd0c5a28dca85814f2e22)) (q (ReplayFast.packedGroup 6 0x36763c591730f1d31ce62c853d1849309e23985aa98170db4ba74a218f2e4c4245ec6752de52296a3d85f090d312d4796480d8c961db231ec67f0c0618f236bc79910d118f6a7b92688c7715a498f462d8b62383ca7645cf8c5a0a44390880d0b9e091cbac8a2106be0c7445688112e9118b618e82910e42173c1239759115a2044174810d14420d6c31d862d0e6215c424e933b09fe13e41f6851f00d601c40a48145257918b62e7824714420d7c29b8c268b9f22f431682910e420c74452863d0c7618d404b8869101a1c0c2e786d718b122f631a80970c7a18ec34588bd18e65304375856710d2203418e8703052214bc0a7917b0b6a124c6054c7386be309e4068aea917b18f431d8635012e21a440687030e420d7cb788adc90d315aca64480d8c7618f43818795101a288412388690daf159c36b4869901a2884123862d05221c8418e88a50c7a18ec3ca86710eca1b748c1856b15a1203631e863b0f2a19c41ad876a8c770c7419c82e30c76091c406879f06fa5d5a406c80d0c7a19c414887210c76091cbac88ad14420d741ad87030c6a1d4442e9445172616c43df8493225e2dd2406c63b048e14dc406463b8b9e22f4613863b0c6a025c38188690dad309e31a80970c7a0c7419c82e30ce21d9438a832f1b3922f631d862d101b18d4576463b8c6a0d7c58b80970c751b5e3908291101a44a436b936509225cd2434c7030c6a0ce4171856306fa31ec6f684930a0a5c22406c31d105e22bc1c693850342582a31dc35b06ba1da438a8a928c5b18d429b85210c5a025c24a831d0e061c8414887510dae204c41788af05d20e349c281a10a020624434833f104616a492c854d0c76149231ec7030e420a443a8880d0c7a091c3d2850b2eb214dc51088af06be22f494384fd1c36228c2498c5918e615cc96b48bd8c7a091c510835f117918f6406863d081e159431a8097063a1c0c14885cf225e5b3c296814f09221bac1e38c7b0b6a302e28288af2e1244a4b2e463d8c7a20342e78635012e1c0c64f9287298a316464a84930a0a16ccb84463d8a7e18d404b880d0e061c841488c0b250e15b4a628c27115e44a4b30863d2bde3882613c31d0e0616d4b048c730c0631ba605c53f117b18d458b880d863a18d4390829105c620341239759115e14dc510835b1179288618e88c1aa9a5d6245ec8c10ed222f436e8715225e0f1c1978c0b15bd230689487030ea21e8c0f6840f0ae614b42988491029e5974451480d863a1c0c31a87210522025c4068565081e44b4888924f262258dc24886eb06b6191436b94c1114a22bc635963f18e922963818a20901b229431a809705c60c7445e835b26220a441b68ae715c62a14303880c917b1da438a832f212e0d7454248a5892a18d404b831d0e061c8414882e3114a0d6c36b882f115e0e342da9385034214042d485ad0a7a15b42b48473184d22968de87690e2a0cbc84b853d06ba2a0231ad7390c6a23049ba87030e4222f445248c191825b7c91953798e6a5cc29bac6710f361daa452c8a51182174c5734635a6ea22943818721118246dc33e863523ae48cc1488751063a2bac24a855b0da2575c8bd81e126f22c22452c703118248cc2a68721236e18e420788a4adbf156412348a5adbe2292460c8d1102a0a44390831d05ce0784bae88732e721c0cb3296090bf6217446086dd0e2a2a24bb185ff24fa2a2a460d75d2e7223444399759048e217438188cf0e420a44a8d87690f362304bb385b12c7e59845735767958a5d9629e8ae291835d7446888732eb2091cb9c876d0c961da43cd885d063a16d438188cf2252235c3d98815249e230456a963515b15d8e546963f15115d861ae82bcaebb5d749bac35f26e95d7e1cb83aea74744a48e493a2aebb5d74390870311795d76bae88d1102a0a44390831d2e935d24174575da25e2baabadd0af0b163fcabacc50b0e064e12babc1a921424014b56915aaeab1a3422b57538cce2b32a80c6892a01478634691e0a7474e8c2925751881e159429a574f8e2a1da2b05c5010b515696382960aa28b0784b938ad8914b0a443a88345228a56944118635114953b638094ecae9b06ac20785650d1a11ec897845313da1692ba5c51b2d0319cc24283fb07e65a04a81574982222b72ba3c11118b15d161a58f5508221162b96c47b2e595d0e2b485a48c6f219c8958636ae83158462c573f863a0ba2b9ec65d04cd4dd639086ff26e95cee338879b252d5ce61ad964305221c8418e86db102a0ba4416838d03124d9446588d703224ef2b9bc47b0aca5b3c0b685aaae6b053c29757338a16091ab98c3cf09fd4de61e79378a5c314bc29886e325c15cbe06587b6ae5b15942d5537585224dd2b95d723029616a2b94c64b0ca21b02b93c7350d2a17cab91c5a92b8e16aab8dcc5f15b95c660779688ae2b1a242fa5713890a16aab88c0a5081610dab87c67723865c3c0165623adca5284b11570f875210c29d9c31927655c36af69322a6ff16e49bf5637ac6e1d92b81c49324b1480e39085050aba480ab7dc7032e2559be00d966e885f15cc207842f078d4ebe34493aeade3157432056e98e060e94a6e56cd8ca2099ab5ec6e30c9614ca62fd3770ac2215c62f54e98d0253a2321c6910e5e190ab5cc68922715a6eb4385f8acdf018c085566b87920e82b24c51f09f5) (q (ReplayFast.packedGroup 6 0x2c1429b854329e6325462384090ce6325c23a93e7119a4d82a79c537225e32524fcc6dd0e2a19049b488d10a8a1c6c43992690bf6090c37187ff227217cc2f889f927522ee24fcc1f503de4ea4acb89f90a6e150c62c8c25277725e489b5369a77a190285cc5591b291906bbf85450c813c7634385590eed320e202868d090a19cc229947b2955301e9bc83cf26724f7c08b91da8c835dfc29f8ae90c82320c5288c0699075dfc2a48c828a6b159429a4c83a6d2275c4ec94f28c835d8cbbf97811906190429f8c9c8c835dfc1af97490cd21bf495392a5117e444c8a38d950a9a190431b8b369b2b1ddc3ba86391b291906bbf974906be19a437e96250c8218dc5e146418c821a3cbbf974906be4a9446392730cd21bf486886e10dbe5e0ca2491e50bf615242e18f1d217219ccb4b50b98a7e30c278ec6e527765b84a8e961b059642e425c8f1caf0718dc6494c83af025dfc1af9763195e18dc641578194a22bd2bb8c5f90c495d8ebb18af50a8a5dfabb1c6410dba59c2b78c7992ee159c63cc92baa7bb12142d64cc58e5a5bc265fc07528b532b623a8405195319cc2184c9788ea101434692ad08a646aca3d918c989718943634c3781c604949ee4a4f8dc61b74b3884f48c83325c527854d0dc64cec52786410ab2312c5288549186d312e52797810e2a326c6258a511959312e2ac8640949f293cbbf4c178c3e440a527cc97182e5d243718a4f0a8a15249528c37226e05841af8c06949f190452786811895325e60b97810e2a326c2a28c82989722fc8898776982f5e045748a518dc644b2527d7810c821dbcba487170e2a1b7464b8ca9149e231c45f92732226486465f8a5118960e9491e85fb0aca1a4c2f8947b0f3a43ca528d781192e1b8cbb14a4faf02325c5288a4f0e2a3314ba492a529e60d7c60b4ca999521c542a28cc4af031c5429f8b12aeff1c54589577d8abe440a98bd1e50d261c5c37186dd0ad253c41e7851127be4c5aa28c6810eed19063208af5162a1c5436e968d257519062a28640a597124c28192caa6d31b8c9a152cb8ea20a44088872d26d1190638a8b150dba5a34bbe8c9b0c824b2c95d9287195a31dc27e81a90a06406ca289086aefb1c54b468b150dba0f1a320c7150dfa1b7434c91d111621e2c60e8bdb0a9a1904396928718ed5dee3b7974aae931c5cba48afead1b025c3d2522786be5a34913959caee71a3c8b75749ae925decbb952058dfa1b8c90253178bf217c498b81ef0c515dee371912d2e921c5cbb4577987de089431457778dc65b7aa7dc69329f55b8637286dd2dc154769dd951d22115dd61c186a28a6b1b94371836702c20d5c32e8534aee7151412357718d165302bb7c0972edb1b7495d576b8ce64e7abb4c53f15c55d9ea6f8ac4aec7159499d575d8ce62b12babd6a924592e8e37e86dd10ae21cc2688ba30e855d3606780b4ae97025c95d572dae9a5cb2ba4c7150e2e2c02b7dc8d311a249cc43996faa34b1c6c8d29292ae731a743ce57358ede025a65dc6030bfa32ea7c9c5671f255bee38d96faae631a5c229570588a65bfe1f683d0adbf103c2b9852ca22b44549de56d181b60a1ab45c08f02cd576e1fc95daacc33b940c78f96ac470c843828740aaaf141c88c53f58aaa47e639291f8a20f08dc90a4c4985161c444514c1f837a0c3a125c21b037a092c0fc4bff893a44b25f6c2052aad2e26805901b09723c0a5b2c705101621cc9fa968b2b492c6e33986c30d8212143cf4807812e4b423a5c097048d106620c8b890b9e0dac55e441998362e241ad82e3065e0c742e788070e96372c58d8c1f16ca2fdc20c88c50a8a447c1238bed0a7e537c5ff4c1f8a8a2be456f853f2dea2bb258dc74b0e0614142498b1b1525201e60d8b8906b60b8c19785cf183e2e84624910705160d6c381831d1b9e372ca5d8b1b100e12dc15f5107892a124c64f96f518f53126145831d0e42091c6e78dcb272e5bfa5c4cb8918360b8c197831d212e2a4c1b18b169837025c3cf4b898b9e2e2460d8b6512fe2604a26853d1705306e60d8b890a86091a60dcb89012e45542e796d10ed61934338880d1836588c6084b8985c60cbcb828b89048e5b7c5674b8985161c0c18e85cf0e4215e42859759115e5cc45f689e113c6513461a9661220e16c46e18dcb18922e2462057318b9e14dc576936f15795c2622f858e971313f45c487a2ae0b173c5b28b6d12fe2604a2696df17065bce29b8246adbf025c8de565d88ea1a348fe52138472484ab1bd2652ac14c7e339931e8f831f048d851ad86be46b2b19c6ff270a22bc8d6d1290f5e46b4319875ca5e716dc9794ba586d62e929cfc759273d536633b94d8a42b1d5c90a516f8eae45bab16c47b2c6554063379500a6ff1d5c9bf466b8e1a19aa8c6c673231948f6386923cac171e54b165473809651ca461c7972c1520361b5816106ae1b9440688c2a8ef011ca3b53018e024c02181c20b0605564e01a9592ac17159cb0587652c6e1b7432894c0ac17159c322864b298257be375852ca3e719148f955d78ad647caaa6c53f0a9230ba8c1c6dd230553de3979704a6cb121421b843b28c2101c17c9502a63f121436243bd8ce61afc1de86c4a46711d42294f93890a5c4c2d281ab2e953cb611282d69c431214b8985a52d02494270dc5672675383e2ab81111f25) (ReplayFast.packedGroup 6 0x3a42a686410e365d2438a86fd0dc61b7464a8561171617fc2a58c5890570d7c99147f5ac2653b23bcd5552c11178e51b96352549152e2a588a68b8f17fc45391d70a970edc46884f510e64c92286c69b0e2e1b8c36e87ff29e20f3c9d491e50a22144c2fc8a4f043e0054adf862924be02c422a44a98d1a114a1e6c71719050a6e43f977483d707ac2ce859f203907ae87f85a1202106d643d92ea81d71c6c5a440e981d25d2432085350e2a2c3c320871b0eea178c28682e301d207ac1e686412e921c5415786fd0dc61b7446988d1119e49cc44391c9059603ac0da84170a7a48f464a85fb0d125ae45a585f0836b1bf415797490c820f340f580e90a1a0b8c46888d324e6221c46791c901d6178c43982470e361c5436e8779188e4eecb5c8c2481d721cc38d874d0b6217fc45d92eb0e7e58ec25484b50c6249642e381b527e61fac3fa829b105603ac292854a8bc71c5407481eb1575143632080e903d60f3412387150dc6143429e85e3225a2ff22f1c50d0a7a03a432097490e2a1b8c1658bc51126317c4698c5924e64bac91e953119291436ba486410a6a03a438a8b0f0a1a125407481eb0c820f34123871b2e921c5437e85e317d62ecc4498c5f11a623444678c2524e621cc8e488a5029e1494318963b277617fc62348a58ede4e3a2f1c641079a091c2f18779890a19cc38b86e10dbe41a4b658405295608e48d5947b2ea9178e32080e903d61c5437e8ba911262344439960901d207ac38a889311a221cc3208c5f17ea0f34123871b2e9217fc9dd8c148a6b5bec949450d81d219041e682470e2a2bac5668aa729be5c6a074c1eb0c820f34123871b0ede1d34ba485b1055e1bf437186690a7e03a443385490eea234c46888d72df649cc43987b32c7617ec306860f114a4db418e850d0a0a12a425a92590b920a4c01a81c90fda178c29a877905961c5457289050d121edc58d81a5277d1de61658ae68a6b190438d8535185a4eec61045e38e2e1b745578ab506fa178c34487790be22f7ca3d856321a5229654a86e305962a6a433c6690e3627e2074c1eb0dc603a443388a50c825d24334871b0dfa27e62ff921911a6234493988732c7522961658ab4910b0f24229486781d2190438d853f2e9219a437e877511a6234493988732c7617fc57240e98a92219c29f8ac10dfa5d24320871b0cd21dd4469927311a221ccb1d85fb119e1ebc952835b2df6219c171853f079a091c37286dd01d21d0c18a8ae70d1219cc242929f24fa44e42f88ad12e2207d486781072d0d03a632097490dfa1c6c334877511a649cc46888732c76183c30688d50fd207ac3a685b1055e143425484b524b2172401a81b303921fac3f6829b000603a407587b7034a0672433c641079a29441234779a9be2ab22f1cbe729be2fca165c161170a315a0f5c6410e365d243bc8b290ef2190431a8339079a091c3b797490e2e1c5436e92b910e221cc0f5837d0c6e2f141658bb90a0a473c4fc85ff15465ae45eb42cba9be158c5d990e1074a48f4975879d21a617ec5eb8689114907ae44286410e361c543bc92b910ae1dbc19c82cb06fe178c88483b7262621c4ba494490bf61c5ca3d81f70bbe090c4398635055e1bf437293bd0e821cfc4678315064644a4b6e886709de12d42e3905103d650949f948858c821c6c38a92b910ae1dbc19c82cb06fe178c88483b7262644bc56e45e38ede0ce4165837f174619043718715079a091c3bc92b910e61bf438d97490bfe1cfc28088850d0a178c1db91cf10e24bac3ba88cf22521b7485d88670ad213d2433c86718b142ee1db871521765a6461250bb8dc61b74a534ba38c821c5437183cd048e1de438d8775119e44a4433936885971c5432083cd048e1de495c88710e365d2438b9361228253cc5d1938318de158ca6f90bb188e0b2c1d2923d213e434c39e83b507e6436aa79c6410e361c549c1882719294e0e43988850c825d2437286dd11765a8c97b51418c821c6c9b092b910e64e0c5d186410dc61c5438d83cd048e1de495c8873104e45040a7975118b24eee2b49204a283450453c53838c821c6c37e86e52ca54d8632083cd048e1de495c88730d0a190438d87150dfa1b94371863726c2594c9b4d12d19294d86343912d16714ae646893bca2df15a427c4c73881e58b23bcc35f0dfa1c54ba4864118e60f3412387170dba4ef446988d124e621cc8b785fb0bfe1de458483830d1216d42f883cf15b945be91e91cf159a2b742b48c828ef318d4553871b0bf617fc584927d2892078453c82310ef131ceb1a8b0e97471904282849317452d2e1e78c7296930d7c594d38325492c8eb2e93e72556035c14149f98e364a4c9fc94ec879b19041e6889311a221ccbac43cda6d2234443986410e365d2438a850b0a8a49a4a7685ff13f22c8c29b83cc96472c8c5a4868f16092c8e344869516950f36320974910e61c6c93485ff0bf61bf4285874329da1c5437186dd22de1ffc89c85f30be2150c5948aa313322ee45e28bb316460f3499996c712f12ca6a2481f5129e2cbc5948b39079a4eea8b7c3150ede1c5437286e10dba2d245828bd7192a150c623916f25722c6a4fcd7490c824da446888730e3649a42ff850b29da27e4349868d160927e612186412e924da446888730e3649a42ff850b29da151438b871513f2)))) (q (q (ReplayFast.packedGroup 6 0x87c0fd409999ee5a5c2ed80991af635c435c8d729af735ec1c28dc90d7237324f0c3fb1849026660a955f0dd21bdc37089e106de2e1416e8171020e05ec04c95ed24a527864f092812c763054aaf96970cae1bdc2db85b906ce376c1ac92a304fe4fa403a80d7013203b43129528a54708a48cf95289bb7557c37486f70692367c185806916592786aaf85db2786367c3a28a5f0a92278267bcc150b7216f4b5c8cf7043607ec6ed92a302da4f0a951c6f70dc20dbc0bb82dc9bb7176cb5c8cf70b7a58ecad68c152d2e195c37b86e105b2534458b93e51af7376435c8dda99ef5ae406d8c152abe5a5c2ed86e90dee0c2cb63827f0dc2305437b85db2d721ba418596972abe58ec09d922d2d8e54d416c80db05c6090caf68615254601f492f8cf727ca2c5a67bc3d32a9e37646bd8db71b1633dc6ea83fb006a083c0d881e5017e375c3fb81370f5954d606d86f70dc205dc16e953506dd5b1e32b86f700da09ec114837f1b3e0d5c62b81772a5354a454952a394be25fc951929aad73306c2ed86e90c9e1bdc32386c501ba5ae4187813b252e06bab5cc64f0b6e191c2dc86c50d820fe410f8624982b5a5c2ed864f0b6e191c2de95cb182a1b043cf95231ae25a8e32786470d82168c361549f8b3e527a29dcaf90a762bb2b4cc5b90b76138c1e84d779aee17046c756878c8e193cb4356978b6e2c0c2dc8b150bfe2c2ab43cc1b0d81596e1f89536a3b3476495256539b3e0d5ab1dc6e90dee16e42de830d11425062929c71724a55516aa28d5aac6f03b404391be988f19543238c46ac4f16f42dd9626ac67191c37081790ed9584eb098b10ac5b16dc2dc807500e6188a2edcb112c5a4bcc2dc85daac5b025c3d1562792f2485ab12d5231ae1584e2dc8e250bb7176c65ac5b70b7232d465e55fd81a20a14af6c6e90dee0954129830a9b37366c6b18d610706357aae5c5b70b7a5862abccd712af2357aacbc6550b6e191c2dd83f1086e0ecaabecd6719ba3544060812d2c6d55de09680c10a924602abac0f52af955562718452aa631a4c1e795eaaa3b0fe461254f38c9a194c360538781d229bc9c354ed81b619eaa6ac3f724be147a922c3f72489529e1238af4a91709cc83e543d8c8a50f287ec58b0b1243f2a23c3f5001d5046b998742a7370b241965373a7364dcc557539b8abe157455e8aad012e4a1a9b9d12d225e1bac55685612e962af2998c6dd0dc64ae24d8c9b926e650449cd89ad26620144025850108aa4a64a12859d136a268c98896e9136150469cd89ad266201440259411284b11cc22a5411937a15244d153bf893a4cea85dc40f21754eee34b840508b94e6e2bc9576a41b1a34028804b080a48329c1c54513594dce38d871d13824da455a5331a66255da8e9c71d23a54da6348872f0ffd4d8603180670a354cc603180670ad2146a992c68d0c9610fc35f4a3787da55d214dca370dfe1994340871b0ba658bc14d88d2946f199451b959c8b8f09cc2e396f6a62f00f4ae553138e4e4a3a95cc04d00a213fa93ec47308752bce5798ab6a46f10bc767912c95e72bcc2ab8161224e2b62579d64b15e5096612c8092880310042925233898a13247cb5205870e42f28fec0ed26e517a602885e8a29f12748a751418352405a89cc13d276d433e39b8714a17f11cc2d2481f880a11cc22b46878d0e207a85dc69708b9414640586da9ef70fac1e84f238e12589a368c4930e4a1b42767c6eb0a4e1e2a657c1f52bd5325e207853298f312549984c47814a10e2612c5b90b6e1892610c4972735207e40f8c210d9e5042610d1b70d96207a60bc6650eb9305611281d897e73b3c7fa818f1ef52fb610e8da897b303a416f82db04464d425d9cf7f031e3b4a36cc0890059072e3ab81ca8da71a743d146cd8db21b4c366835f2bda5c34afe875c97475ccc657850318f12e16074803d00760b724fcc0e900da00f401d806b2cb51c568bf85f92ef217ca320c4610cce5bda2e3d447071d152e3cc91f681d3152c38a80e92d1a27e22a5c6410b8e152c4fc87992de527e62a585c70c821b7495d96f28b8f27e42e38641048e1c54a454b4b9e4612ec85f4b49880a48ca341c31d0d052cd67668f79031e3fca341c6630c0e1a0a594cb2917712cae5ec85cf18312ca62e78bf4963f011c5f645c78b8e152a528c68b23f9293e1af963293f35ddc2a548bba66a305a341c2730d065352453c71f246d152e38a80e9162e14fc0748aed0dc619042a2854a914b19cc242887b881210c23fac71f26251c5e06882531659171e074976e879b15ac04b878a81d3190407483cd0dc615642a5d12d048d143638d87f4836b06d48eb43cd81d2157c28680e90a9a190438d97490e2a1bf437186dd079a4acc5088a130ac2316445285c719291436320854b0e3614344fc8b8b11a221ccba4964d01d215842af854d0e2e1c549028c5918aa152464b8c208a9714344fc80e90abe1904ba487170dfa21ec2a5450d8c8203a42ac82470ac2157c2a697490e2a1bf445d8bc518b214344538c9493f303a42b0855f0a9a1904ba486fd0dc61b7458f8b2b29f6229c59a48bb81d2157c1e6d6fd0c8203a42ac82470abe1534ba486fd079a178c57348a78bfe1de2452c6e3262e11ec603487b8cd2090c2a6871b1716234c468927310e61524b7d963b0bfe30b464b8c908a97) (q (ReplayFast.packedGroup 6 0x6c415c81e50ff21fdc3f6881b1b2e0c9c3ee88630f5a18346fd431b855e31c46be82b92535000606d87dd063600026dbc8631bf61cf459bcdf70b4237f2431c5b70b7255a46fe40019bea08240238327103620743fb81e5000206c43de8d7d25120f5c01e822122d237ca18dc0db0412011c172831b273634dc00a801b01c203b468e9551020a1f643de83d325aa4a223eec209016e015c0298dcd1afa06c46dd8da31c2e36dc6b387f71a52079469b82e3063a4e6c09d8ddf01da03d49168d1d1aa215e408f84c12b321f74431850f1bee2cdc2cf8cf9017e37d26dbcdb719f202fc9878df4a7370b8c17293491a6d4c3e70b8d67016e37f42d186bd28b94a6e15a8d1d02ee374a6dbce171ace1fac6db80b71bbe2cde37a864704aa4fa4bab92ff050208a4ba892830f362cdc29f8b4c9c2f02ec0648ddf1bfa33e46fa8deb84aa1af41404db79b9a36da6ecc25527fd3746239834a9b9b572c6d18dbb818e030c1c18d6719ba05e46e94db786424fcc6be4d99818a33746cc80bf19f1366632a864708620d2a6c6c2290d72188a6c5c3891b4536264308df29a53082417281e49a271c3c3858b0099e7191c370876c973f02ec0638cf296b717fc2fe8b0c9497362c0c4818b19d5176e025804f04d50dee68b83891a25096e35c8a4a81330264554837b0132096c5a795cb0bb61bdc3708dcd1b322d6c17282dd23fa35125a7c5b90b7a086c0fe4b27829248b24c0cb271ac10dee04b89810f3d096e04c825b1b122d3c1be837b1a520d9c20c8b9e9b1326042fd8d892d0e1e726c5cd2d032a33b2694c9811a522c5a6c4c64f0c8e1b04b094d2986f60d6c18b8d289a6b00ec2de85bb011e03bc0164b4f8c9e195c13289551bd5096e12d8a7a93030dec1b685db130236ec1bd8099261d292eb16967a930302645ad49558b7216f410f81fc86f725546e885db1b6e2604525837b253635321bdc0990bb60dec6db898112fe35321bdc6f71b6e16e4370837a949702641be4981809a013c69a49558bb616dc4aa8a4b0036018c7d08981021635e2525c95515260d744968d4d1579255637085db0dee0b642db85bd12aa01940ec49558dee096c32b895506ae385c37086470eda2c5a4aac0990b721b842ed86f705b2456416d8b850c9e195c32380ef237e023c525895506721db41be826b169d25562ed86f7170a1b8416d80ef237e02642dc82d922b22552593d52d1ab9292e2ed86f7170a1b8416d80ef237e02642dc82d922b20d7c4aac08f0132193c32b8d9f164e0df4135437b85b20b6c8ac91fd1a69096e04c85b90b7a090c100825b06f636340f18b0a84b7096c0f185b91615096e37b865712aa0d5c2dc85bd0132090c10085db1b120c5c12d49558b7216f404c82430402376412180990b7225540f18a4b1b3d34d669a82e51b154bf6ac18d26a58f16dc2dd96d907654a8e9518d688bb7176c04c946d2a6d4a8e6ae85e11ae1494e20b83b2a3df01e4a9b4dd9870236326d7c3e107ce37da6cbcd7d2b0e363a6bfc5b90b7a546267bcdf30b8235fa65acd810972343a2edd697196a176c04c864f0c8e389467b814b066a5a7403d86c30b3a147a67bc0991b2e4ff467b4d97996a176c03982271b5e365c6ec83871ae25a8c8ad4d978bb637ec70c92a3043a365c02382271b5e080c1ef82c9233e05dc0bd8d431ae2339c09580c70842460267bd2530bb6026496381432736376401d91ef00fa33dc53051ef807601846a691eea58f176c70c8dfb254712e469352538bb638647128cb501321e6c9a88d710b12529a4aac99f149a078c4aa4cb58b7a16dc9fb92530c8e1b843b6879d1969494e65a879d01320db41974d87aa8a35c265ac5db0b6e38946fe8d870b8232d465c4cf786b633dc70b4ddb84ce0e026a6c6570dee594a2edc5b9013208ac2db93fd0c4902666ed85db01323534a53892d125e589c703c53715d9376eb4b80990bb619543238ddb0f361ae435e94a7162a150c2858acf1c32585c2184ddb8132375632386e10ec937261fd8ca49a9b1e6c32786470dc2353460986c49a9b193c32386c10d8a381c66dc22b2a3932961148c24982b337420f8df48133306c04c96971c49026660a80990bb616dc2dc85bd04563294312951d07f6336cb0c95690dee1b848ae8dda99b708aca8e864f0c8e336a694c5b70b722c545818dc91615336e60d86c4982b02642db85bd182a353419481d9013230546a683292d2e16dc2dc8d291c0a47bc312951d07ea2c5c32a8647086a385c66d8dd31baa107456751ef9bb22c5c70bc35f157934a604c96971a52306c2dc86e11c2e51bc7124e178b6e16e41f995b91c4934a669495972a6d34a660d8d289b9337249524ddbaa5e16b4a534d29aa7634a26a6c0992d2e32941b78b1727ca376260acd4d01325a5c32b86f7182a0d6462b82f3194a355e6a181891aad372697e92f69a9b35349e1861502e205b404c96970b6e16e46b88d0b045618941fa83fb2a71353604c96970bb6195c37b8cf706ce24bc4968c1506b20bcc6a68ca51ae1353637486f50dee1bbc3708177258e033c8ad867b2a0a5a8a67bc6f70cae0d5c60ac92f125a367a29dcd4b1a9a0e246a44099982a176caaf8cf7013214ec70386f70dc20b745498e170352025c57c453b9b361954323803b02f6589c58b853b15da15048f78ace9af7) (ReplayFast.packedGroup 6 0x1f640008df5063618040e68dbf025e00cc15c81050006002c924431b839a36fc09780b7019602fc06280c91b4633e466e8d670636021c6c782530169188e000846b0c45206e10d82532395188e0008df50c0207346df812f0066193c32387bd0092011c0218df31b1e33e4311807b07da0fbc8e58df71bf6094c39e8da30d861a7c5864623806600046fa8601039a36fc09787bd009237ccb4c8b268c030f4c1f183d70c0237da000c1cd1b7e04bc08080330dee1b8431180011aa2039445082af05ba0414ae587d91b462d5c67c8043017a1ef41c48d671bfa03742d181af029204ec40d4b57839a040437b86e111420b74ae58da31b7e16dc2de80d30712359c6fe85a3035e01dc0ec48a1839a36fc4508d671b1635fc5ab8cf89aff37f46f58dde99b709541404b579142359c000818b1aa122860e68dbf025e0374450831b1b1e2d3cb1d813b0ff206ba450c0011aa203940e68dbf025e228408287d90f92368c5ab81e519b92d5e6d181cd1b7e05e45ab4c718b6e16f40ee4b578706374a450c1cd1b7e16dc2de8551857207746be4001839a36fc0008d670aa20adc0b68dd28aa3073408086550dee191c2de85bb0dc222842a882dd11d223944bc8439150a2cde29e8a808aa316dc2de81dd039a1bdc08086e105b600042a848a1800205ac6b34001839a36fc2dc85bd071237f46ef8da30d7a22846c7800104860a02311c5b70b72080c10b82131bf6368c35d83f90c45073659b81cd096e55c46fb4b379bfa07342ce8b27896e37da431c08101391fe62d18dfc8aa305b46b3425b84aa4bfa0f2c0c32811073601981e51b1e011c23585511b46081c0e68d67025a218c121824519f2558c3fc81cd03ca363c2a88da3040e011c12d80332af91fe62a88da303ca363c019804708d6081c0e68d67025a37d412d8863048a33e412187f90f76212c97f807500e24b242368df70af2147a431cdf50ff2096c13c47dd883e028a0e6c1cd08d61f1432a86470fba33740b596330862485c25b8b3718511f7604d8c15014515460e687ed03ca363c59387dd1ace572c2a88d7c8fbb218c67c8ddf0fba062c69b96111aa12c9e4318cf9164e05cc6a881790316359a593c5bd0b6e58646be8863044e07940e687d50202193c32b86f70dc2374c16f82bb164e02246a880e5020a04b40928d671a6e53b4170826a964f195432384311ea9218e11393e91bbd1f862db85bd03b115462a8956b1ba5154666e81cd08d61f140b68d51182a577a235cd991be9096e1e987e0839b07340f2cd7f05e2377a0e6cd8f03ca34dc092846b0066011c12d87b7039a218c66e80c30182368c2a88d6690c700e46c781e51a6e04942358033008e096c3db81010dea1bdc6ef87dd1b46031c05e8d6719f2012c043816b2ab1096e69b83d30fc2336c12d8dfa90370f4c37486f70dde16e43708df707b2550c6c447e18b6e16e440d41e583ca1f846d141e58c9e195c136886304ce02c40e6813d0cae193c136886304ce047c5938d8f040e011c01985b70b722d5c6b3812d03c92d5e09e81cd0cae193c136886304ce047c5938d8f040e011c01986e9035e15a45ab8df724c204c422287b707c637d25abc5690c9e19542cf9554964f1ba405b80cb018e37d46b38447088a06bc2cf926090c7218c05b80c3017a33749ff8cf890c7363c1038ddf039a363c02380330b6e16e443181e58f6e0f4c0f248638cae04c46fb958b06f2315c197481bab724a223fcc5b70b721a7434f861f1bf51f8609e969d039b07341798dde88d7081c1058da310c637ea0f2c81b2b7237ea0e6c2e31b1e011c3fc87e100661ba437b86ef0b721b8469b8313024a038c08984c10fba368c1038b571bf231c40e68075016e079443087b719f237cc12283b908d507360e68b2719f2063c6b34c71824a038c08984c10dd21bdc37785b90dc201e40a588611bee510c6f941e58dd21bdc37785b90dc201d405b80d310c207943db41cd964e359c06387b7088e37d422781cc964f2c9c0d74b57898216e42dd84c7099a37dcb7f8df2964f16542cc8df71bea0f8cb9747dd844e1f749f48cf88fbb063c0cd8d671bf2051c06d81af0b3637f218dc0010486036c18d82e305ca34dc6ef813b035e047c1c086d705010c6e18d88631b6e37ec39e8b271bed0c6e6fe8aa503c2572c3ee8b571bf6556c06d8209062a011c37486f7061e06bc40d85a31bea0c6c193881d1b321ef25abcd7d062a1bdc37081410276347416e941905722d5a3eec0db0002090c1148dfd0d720a12000cdfd0002048c09981371ace37dc2d0922c80031f740008c710412572c0238d7d2ab606c4978400180020b8c17291fd1a6d31c62db85b907a637f46c68c711a6e37ec944825b87b637cc22184451bf2066c67c41e59bea07361eb8df2800300046b395cb03ca0b9469b8d1d1afa0ae40d8812f2aa208240f080470fba0c746fe8c710f6e1eb43f687f71b2e079c12d8dfb0bc217f46f981cd07d60fb46fa92c91bed07362dc85bb07a25a6426084ef1bee37e42c181cc98e316dc2dc83d3103636346fd481b87a636bc1ed8601ad3237ca000d5cb03ca0b9469b8d1d1afa0ae40d8812f2aa208240f0804701b64e6c00a801b01c204ec0d78db7020a1f4c3ec87f70fe2079c6cb87dd00021ef48a986011bf5079668e812f2aa208240f080471afa))) (q (ReplayFast.packedGroup 6 0x16dca9b807b03b20b74acb86f501fe05cc8d58d79190a17ac652ce19096e349a642c2110c9e191c36182552afd2e56000804b2a6e01ec03a803f042254f40d0864f0caa16dc32385bb01ca0ecc21b971102f62e546a6919f190a355cabf80b504aa1b0c65285a718e132968cf86e90dee0c3c3c1837c990b1ba437b85b90b7a07ec0fe826106192d5e70c95811c110c0e6d283891b8108460008c8504222d5c1814b978b461af43d24b958dee16dc2de86e105b254dc03d81d896af033c32786550b6e47bca9b947b07e257ec22945eb8b7255745cb8b5b0c0e2e52181c211190a000426383030b361314a124303a3de06bc2db85bb00ea3292108cb57000216dc2dd8ced05f2596c6b88cf91ab6084401a85b90b7a35ac1f28d1d2c2e35b41818d5f2af2341406585eb0fde51e46968d35043a559269acd5d27e60abc8cf45eb8196212cb0b8d6d0b6e16ec2c3925308dd0c0e68e96171ada35ac6b8804b007e16e42de85bb103635742f580c519a2021c016858701da34b41818d612c761cf41728af517aa169c22792a28607347402585bb0b7a00fc6b585eb018a3344043802d01da34b4b0b8d6d19f2356c40d8d5d036203446b883e5044e46141f48d6909920c0a2f5ccf91ab6206c6ae81b101a23474b0b8d6d01ca35c46b583e5042200d4025803f0b7a16ec2f58cd1010e00b40768d2d025651dc17182e51ac2050cb4e45eb9aba011c6a48d711ad60f946ad8211006a16dc2dd80831a6a1edc3e285eb076534d66a480831aba585c6b6812b1a5a131c20b919f055e028268ed6171a1612dc6b64d059ac235c439e8d0499f335c467c8d612cb6585c6b6873d2b96341632786472af21b0c5864cf98b6e16f49fb4c8596ae32146b94cdd84564612652c3af0caa191c06e950c990b0004b0b80011bde00046428d05194a337468295370ad2113c03d8cf92a92191c32786bf2a822c347058e151c3a38945cc869f099236c46a295fd27c12e5e2dc8b972ab933e6a9b807b0caa1bdc2db86470b7a16ec37083b3086e07648ae4cdd819e516ca9b4ca58c9e19542db96da990b596c0004c158c9e16dc32385b90c3e32943624bf98b2a518a5abc0012cb6000405588a18c9e195426284568f931f2404e43078f920c1a3fcc0dd033206546728ccd0b321b6609d81ae8a1f16dc2dc850e8d770f64a19450f8d764a12263c5b70b760eca262c5b728f50c6e6a0831b098a131c69c431b9c06133469f42d382764eda04fc04d01ea1b62000c0011a3a143c6a8809f02d2359a04fc2d31bf2027c0c98cf885a7143c6a8809f19f20b4c18d85952b62359c0c78d368a1f0b4c18d850f013e33e40cc8df88a1f164c6fe409f813e34dc02580011a3a34d4287409f8ff237d402580011a3a0b4c18d8579007603b48df807f010e337460a80c5013e1f3442795bd1be6217e1f696988ff30b4c18d859d1bf9143e6a887f90312359a169c7f91ace143c6a882d3031a062c6fc844719f1143e16987f91ace0c6c0008d1d01ca33e40c98df90b2e37f2169cdf70ff2359c18d8579000234746fa83e301920b4c6a880e502de33e466e8c152c020c1a169c7f91ace0b4c0008d1d00762d5a169c14f06361fe42d685a70a9a359c6fa80c91bee0f8c09a85790002347466e8183182a020c04f88a10f8e1f3469b8ddf0fde217c427813901da467cb0d811906021e0c23782af05a613046cb809928a25bec28747f98636000468e86550dea195c37b864702ea05a40bb8533087235446e98cf306ae1fe460a8beb1bfa166c6fc852306be2f825f5cc3302ae2faa3fcc7f906352d5e450818b1a6e33e402696368637000468e8b5701da04e45fc831b194e00ecb138c84994f1ba437a804d00a213ea18dcbf90636137c5abcd3716ae000468e86550dea05a429981cc99472b342a28ac2839b195432386e10399321601d8647237e042c6239445185131fe63f8ca70a6e3252638c62315e92fe60008d1d2c3634dc5fc921702d22d5a5fcc0011a3a195432386e117f2359c0e6c17502ee07325fcc0011a3a586c4508d3696af22846b341cd88720732593c04b26f5255635e946a9143000468e8189031e35440728cf88c4716dc2dc8ca28c0303b48df455181da5652235c6b70c3d0c6e6fc831b1aa2148c32a86f50a5a000468e86470dc211ac3b681771ace15fc570446b8caa191c23584390dea14b4614446b9bf20c6c6a885230caa1bd429680011a3a195c37b86470dc205d40bd8d671ba60d5c3b6857f17f20d7c642431b8002347418d816f19b90c6e0008d1d0caa1bd429686470dc2026c21c8171039b1db461440e5809634d2001c5b90b763dea000c001039a36fc109820f1b46572c6be4001800207346df812f000634dc071831b020a11ac072431b839a36fc2db85bd055e1542072c0e3008a37d40e68dbf025e00cc2dc85bb0fa61f643ef87bd07a64a241eb8df307a2130408982e305ca25546c74003800237d40e68dbf025e00cc30086230fb20c6c0018cf900861edc3f680e51afa0ae4082800b03911b662de85bb00721b62072c0011bea0c6c0198601039a36fc097800319f2010c3db87c50c461f6402685bd0b7600f463882af020a0384072802d1aa2022466e8c15060d000e31187d9009a07346df812f0b6e16f40018d7d007a55d46a880e5020a0abc0ee40038c46) (q (ReplayFast.packedGroup 6 0xe26683bf2a86000c18d809f016e00041d185b70b72143c3fc800b05c62d3c8ad8d2d1ada35c49518d69099217aa005c7f90636069c05c809f016e002c40d915b19d9002e3fc84cd0a1e0efcaa180030636027c029805700aa02dc000883f22b635b46ae92a31ad20e5426483c105a2211400581e8907f1fe418d809f016e456c69647f9899a143c1df954300060c6c04f963b169e20fc3fc89811ac11fe6b1d8b4f0a1e1b84aa180030c8e572c3fc8a2d2a822e5c0bb876c945b16dc2dc8bd317aa2edc6068b56930316e46b68d7125461cf45ea483fac762d3c4c0922d2c762d3c28781412a86572c00187f9107e000469f84b91a1120fe41f80010b6e32d425c97331a4e552c2e08c66907f37141728d928ff300042db85b9196a1fe468a883f1c311fe600084b92e66552c5db44cd8ff20efe26681a7018a027c6b5814906360efa41fc5c117a1133605b831b28c6069c06180b9013e33b46af8447088a027c287881b254635c46b48d2d00020e8c37486f50b6e16e46b784ff099a17ae63295cb2a890c6e0d380c30172031404f80010746195432385b9063620fc2f5859f000616446968ced1abe35a46b7850f1036133421092a30872308a2f5c0c5013e17aa41fc5eb0dd21bd42cf859119da111427f45eb9ad6168470a431b8dd21bd48b781a7018602e404f80010bd61fe441f84b5000216e46b68cff1b4e1664287881b063634542108c22907f00041d187fd8caa191c21c47f9834e031470687ed896a00022f5c1a70172031400080031a7633f4706844f1c22065c6a980e509723482263d12f1851069e0d38c6919950efe05b81ae834f33340d38ce1017e33240728ccf077e065c67243bf813e33440a080b7000212d494e8ce2834f027c66881a7199205a43fc8cce834f027c6688ccd016e03946678141032e57c4672409f818202ec04f95531992069c6668447032233920d3c0c1013e131caa9850f19ce02ec664881b19aa111466f85e1077e012caba81a6877f00042db85b9007a28b42e08cd2834f030404f8ccf013e030405d8cc92aa6111c0c68ce4813f032404f84c70bd602dc6ec8de0813f02ec04f8a47098e16f42db961919de00e4327865508ba069cad78039013e16f426385b72c3202ec6778a47034e013467d80010a1e340c05b8cff0ffa0efc678821b00fa04e425c8ce8877f00042e083bf107e1fb4ac382af0972467c67447fd88ee11e405d809f19fe131c2878d030b1231c20d3c0bb19f60004263850f1a06170437486f50b6e33ac3fe83f708ee33fc27d84c9034e31723fec0bb19d60004263850f1a06170405b85b70b721ff467f9543099231944f785e119e22d3c10d84b92c7601f40a18ce88ffb02ec67580010b82131c02a80b70b6e16e45cc8cf1077e17844228a2f0ffa4904a118cf49733013c5a792412c75291e05d809f07d6110c0008a472d3212d467f4a479a020644675409f888a131c5cc8001009647fc37a8447013e206c28785bd0b6e586405d86e90b7213fc5238c691a1234946878d111a3e17042f084cd18c931a625d8000948f350c0c88a46981b00041d18cf70bc235da5ccc4c7010e111c5cc80b7031a353c5cfc25501692e6626380b71731143e1fc850e973302d412a8de6898f031c5cf84c7019236945cc8191088e36b25cccd31013e111c6a5818d1b59291e68184471c3d11ae2db85b908d522861eb87bc81330f6c3de40018002585c04c425b81a2096a3f0c22b2411188e2db85b90c0e180c5174601809a180204cc0010b6e16ec17c80012cb60262263c0c70182335a04cc00101322282262d38f06f9084602480471b21026626382112a7a2bd4108862303421ba42d384c5181a0262262c00117321314a9b8079148e131c2dc87e11986131c3f08001007e012cb1385b90a7e324a3f0c2110342169c2a684c70002012c01f96270b6e486446787af18d21f8429f8c8c8fc300040258b990fc200fc37b85b70c8e16ec37092a506b635349f282df0766041cb8891be98d313140008b992a6e01e45238b13098f084426280010c46012ca9b807900ea00fcb13831517321f84a9e81a10dd216dc32385bd0b760eccb8894a7005a169c2a68a47098e303404c921911a221cc64285b525ee18ec6344c858e061534b13853f10ce16dc5714c0d8f065b0a263c5b70b72131c644853f1965291e9638336898f06842d3854d0c8e0c5432785b90dc2321460686c329721e6440d867b27d20cdc04c8d8527a2041c55a84c701d637846f28a4725913216381854d0c0e469404b4c0d8c8e0cdca2288abae6a1e72311d53d0342193c32385ad15ea1afc3118e24898b0844a9e81a1115613142d6954115e92e6603d9536972b080c8e58d849157228400045eb819255ea2d7c6550c9e115a263c033006a343a262c211000200fc2db86470b7a012c262953700ea01e403d8b95098e5c440ec8c852aea02d40d081810c9e195c37b86470b5e22ac1ac836b06ea1b0c3ce45af994a06840c086f70dc20b74a9e85eb2a7a068432785af0b6e191c2dc8711294e169c2a685690ada047c04c95ed0e9a1b0c6828cf9161a2e6434084930e4a1dc44689259051a3032682d5671c1a369c6918e030192085434f8033230d33e639e84b71a2d17ae2f5836f0f36529a642c04b000200fc32384c72e2246fc37b86e10b7a) (ReplayFast.packedGroup 6 0x17c2075c11d04d2247c37f871b00d601a401e803f00da01bc48c874501d6243c2ec87e50bf6185c472891306421de43a088eb115a069ca7540eb8e8a0474134891f0dfe01ac034806d00de264c0d380eb0a7e219c48988f1120616e411c9214932709a433485b1023a247c37f871b0e9a23ac2e7831d11e2265c47283630516535c3ae4745923209a433985f18a9223da134c91f04d2249c2f888e5099a243c4c988f70e8a24624c9c3210e0a047436dc71b2c6117c649384cd04d2047445e835b06d223c447b890f0c6a17c44758315096518161b388bc878319e401c803f078117c6074811d0c6a1c0438d85f113f20a2430286db132621cca5c94108be301b4035806900de069c380811d0e361dd4b1888d110e61d043a192f70bf65ccca24929f147d0f06204843884d3249c1e084cd00d601a4036806f133a28d42f882690a7a28124cec91f078204744ce89a9176a264a4d4d157123126761d2806d00d60f0419a803f00de23ac18e90a70f36147cb9990a2878304744ce83c1123e2e9c29e89652cca26a24cec99d134b150ca53499d80da01ac034806f034e15944d28039007e26cc25d8e5f21da107c4ce90f2936700ec01c803f1e56108471949a5807600fc25a84b71e5526762ce859321d1266602292e4932f0a7c4fc4991a7860a948f281f70e6e44d24c5c4050871260e2d8925a930306640ca8f6092f73acc0cb8e7a917b0efcb1c484583523fca3fccfcd05763f9231ec63d12ee0c5c4cb463d863a0c844ab44bd82ce46ca225cf9f27b23d5a134c2391019047608e892c84930c847be411d84d20474124806b002a004c037891f02ce112c08c80970a3e091cb99857306c212f403580691316155c0d79140897b173c70789a488970054009960702cd0d86398927084931a640358015002601bc4588249136e265c08c81672e3a3b3c28d89f506c2529c4618e1b108a295a1b0c111007600fc2ab85031a7a3bbc7c584bd259509264588699002a004c0b3971d089601bc0358699002a004c0b3971d0a363b3c89682470ae6155c01d803f262904761348361116218f408e89b7132e2bd4b2389f50ff2295c29f8a0d049221162a489d68ff313344618a35141a1c34662411d8c7a22c4035806f048e591c28d811d0b9e1fe208ec06b002a047401d803f1306269428281111dde12ec7c547f9807600fc4c585050e9743c425d8f348c7b01ac03785790a3e15e40358069007600fc0d781a91711112e4c585cf13490d8648f83610f321e543a28927048e151c47b436184d201ac01c803f00da01bc31e89b30b9e264c7d78377012e147c12397330e961334529854713a60d8433b91090886112c21a474b8b9e264c036806f0c5228c4a248a3f0bfe437231ec74b04d201b403785450c7a18a42df84cd0be2581c29b8a108c7b09a42a2806b00de15e428f850b007600fc31e86071e6612ec877463d807a00fc2f894490c7a19842ec890e8c7b18f432bc4cd121d18f6036806f148a28ec38e863d06c211844ee45f18be2173c4d784cd137517c64c884cd133117ae38e860324d112ce14e8b8484d301b403585eb0cae0cd41ba803b007e01bc9e8826906d617c44cc897b14ae1fe4388828b09664744398851b1ef912ce390806b007600fc03780970a3e529cb9997591b8e3c5c8518dc3115a12cc3df45f18bd621149e785f10f32314a422c1610a7e240a134c5eb06ea195c11c806b00d200ec01c835123ce486c37682690be21e640d78186907f19a448745f18eb65a32134c9270d3201a400b806d00de1e5426682870c5209a4132844f0be207f23fcc99912f60c6452b46578e660a9430a837500d600540368367066e0c34acd811a8bd717ac9e18ba702c2297c29f8a148bd7267452d841914b626744fc85cf053e26fa1b0c03d007e19dc1b0450f925a155448443618c4e17620e5c73901d20a740e541a7834e01f41b085eb081e493c0d3807d0cae143a3f6c039007e49f232bc56111f917ae2f58559294d17ae2a68faf1452155c89789fc8a1f15347d7892c899b1c4c45e43c186da0efe074829d14dd0d860d3807d0a9a3ebc49681a700fa157c48141a78a9a3ebc0258051034e452420784050637285c29e89e285a3013c02686f90dd60c4a0f4c04f00961974328826a834f0144884804b009a153434d9149081e1014a0592b50c9609b40d3873909fe4cdc2a6933100a2012c22a855f0ab2280c23d95111416283ca4c8a06834f15842af89e480ab0fa4baf4053815205fa005c7332575000e04f80010006002c696817509763422005c003013e02dc029817500aa002c6b580bf19da37646b2400b813e000c029817500aa05bc6a48a4b0b7a16dcb0c8001074605d42878d870dee05bc32b817b06ae358c32386e10eda16e440d800b088a4a8c0838ab5171a0d8465940558006014c0b7809f02ea05ec37a86550a6600046af80cb1ad612d46b686470dc21db4a46859d1ae5014e001809f0002014c0b584bb1a15014e001809f0dea1bdc07f800b00a61bd437b80ff00ae000c01c80b70caa58cc29981a7017e02f402a859f07ee07a42878b9900020e8c2dc8c7f1852311c8df805118d24bf20f4c1951a95069e000800b097633a202bc0010fda12ec6914055832a354a029ca4b1a91002e01c85bd0b762c9a001c1a701860efc00187ed1b4d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe343a0874307ce04d43de87b90f6e1f643f987c5020a0724ab08e2c80d7004c45f88c9228e1ecc19e838b05120c545c240698c0a004a00ac4351231004e4758015086a004a00ac11d1231004e08e834500de294c075894f00d201b41428697002a01ac01d8039002600f401f80b5048e15b49d6833714ae2774190866720be408478490591c8a3aec15d841d0326171a123c34501d6004c03480b5023a01b4142801500d600ec01e8a25035e06a477c8fdb1d4645947e5819b05723d441708fd680df0054075806900da04741428345077e01ac19b806f161a0c84b46906280df00541b180eb289623243d9806f2dce2532037c015289622fc8a3959f2c1e1a5c00a811d068a0c8431e89b70e664ec41b996c30f4900561df897f002a15b4123806f2461091e1df8096802b0efc4bf801501d601a408e8973126209cc036828500d625a40d781a922ca154c2ab8965225e258200ac0eb1262004c03480b5023a25cc139806d050a0efc4bf806b002a3afc41c811b1ed6066c0c790791fb615b40d7406f823a25cc0758931077e25fc00b806d00de1cbc39981fb12de25dc313905312ad0476472811d11d5071e399837324e90476036806b066e133448f83630e160c8408e8669254a231c4629273101621cc0e385fb0e82170c3a486d509720afa0e3c11d064200f401f81c70f3249ea0e3c321023a0d8c95288c510e6202c38580eb00d601a401d8039002600f401f80b5035e49e4123902b1ca6429478c8ecb0e92071c02183df2aed091e190803b007200bc01f860f0c1a091c7898e4f1d8e04b406080430102499a123c3212a3e1b54b999118823b00f401f8247023a091c19083630bc612f450c80eb128a01ac0348015002602d40d781a91fce0e343c1882f1ece44a408c959f06e626ba25ed287143201ac037851d097a27aa2f1c3210d1600e401f87992a06429c72a84211399091e19082470f321b5c01d8f1b007e429c035806f0a3612e48594247848e0c8434e80eb00d601a401c8013007e02d40d781a91fd23fcc71d8ea50d6e4ee47f544cd868a249a25ec507216512ce1df80eb12a617ec2ff8db5128d0d161a284b300d601b445e891f066e23941908745212d12ce1a288eb099a1d6c075806b00d201b40378795117a18a41428337123e178c46f88e512320c84139860720c10d161b68344848f091c511443581d609cc46f43c181d6005c03692351b6a07e417884b2868b12f400b806d01d610d40fd890306d61fb4035806f0a3e1a1c1a283c1250e23aa1e0c8eb0e6601b40358337002a0f043b286e51f610f064758733002a004c32286790f16244c2a68167121d0d1600b806d01d607ec475873300d60cdc00a83c1179a046c18786e505121be42eb87650c9614cc47b814f068a208c43988670fda13340758690897b10d4481836b06b61fb4035806f0a3e1a1c25e912f11d601b40358337002e03ac0fd83c10f2a1ccc3f684cd002a046c184830f0f060a2437c852f029e0cfc411887310ce1a464a289410d222532433c7ed099a247c123869112da5be451846918e02219c2a188a6897b01a41b587ed00d6005400981af097910d61b588eb0fda03ac0358069002a004c34884350f2a02d40d784bd11d61fb4034806f078215cc207848f08b110d6475928711d6240c399836b078e1fb448488eb266a153400a801302ce10d44878912886b23ac2668039007e01bc33c918d080a4c6c2218434921301ac03481af00da0cdc4d589b712122562487c06b0fda01bc28e8069035e13344878a23143225a450089e70e020a3438f8c20921f01b40358337121e283429c89d6921f243c29c89c302ae141c7e248a7914e270a489c7ed01d6250449e85391275243e4b2890986422112481c06d00d60cdc3f6806f0a3e18f483648fd854a0c4a47bc0eb0462237a475c3bf1259219e30385ff147d1fb61df809701d6237c60588e501d64a04036806b18160cdc48f83210fda246413990628fdb0efc49688c312064a7c29e88f68a1f1a3423d856529c90efe1df850f12310efe48f83bf099a2574b26890e877f0efc493477981d244ea3a2c03b007a40b415d8f1a8a1f143c1df895d124e22f433880eb0bc6239448f87010e364a041908b8b11a221cc88c92f70e82244c2fd86890d821e6cb99450f877e143c493468780da01ac19b803b007e26dc12489588a1f247c4ae836d11ca0d6c38d8b8b119e44a4454836b11e10efe4ae88eb10ce143c1b383be8a1f1de4472850f0e8a233a287c7790d0e1dbc48488fd23f21fb428749098d0e261c48194df1e3a24224c3c55f26b5219e47587090ef219944ae899310ce23c2475c77912ba23ac13986870ef219943408039007e477c469887f2cfe1a924aec0eb11bd1a1e2a486870e121de4332868113ae1c6c2e99323119e0d6c4cb895c8d0f1a1c2a489868d0f1c243438779007600e4a74835b0a9214fc4e381610309265e3bc87458f5e512a343c0eb0e8a1de433289a106be1a1a4c9c7790cca1a041df835b0d0e26dc384871b264525761df895c90cf4934953468784621a1a3bcc9190a921514a53929f11ed1d162a4893a8caf0a2c4c145f1a28e444c85c45e38cae249a2ecc727299d09a634086a2834f08e41b89482823b19bc2ec40eb84d2247c37f811d007a00fc07585e30536243c2fd85d90cee) (ReplayFast.packedGroup 6 0x281e63b8b4d23ca2f6a502c89b28f60f9a500c6450f1527e6956956327cd0406080831505b523ee10c88fa93a7042416e4619811602a20f7c1ef0c3228aa454c38f24ee22a2353c7370d261ffca9883cf275207d410f85ef0de22594208933908ba0fe4069809101261a9c33b93c88bdf4ea4a98821f03ea0f3c39b86930ffe274c27a9379022e04fc4a989f908b9004602380110bdd243620383a08e7b00c401b8e611c9e1cf472e48efae7a50ea160d1932d1100d601a803311c62434477870f051a0b0401a80370e1e17220f2c0c3040e49940f249fdaad60aec3f886018fb21a1a009c0130c0127e6009924493eb004c6cf49eb802635324f3c0132c4d277600994d48bd3004c2f449d78026442a4e9c013180d2736009944c938f004c71049c3802647824dfc0132d3526ee009970e882b004c20a49b78026551a4d9c01316e126be00993949357004c999423b802608ea4d4c01329a526860098cc0890f004c2434899802622624cec0132c7905960098164932f004c92f4993802635624c8c01322d9261e009924092ff004c9a24979802625e24bbc01322a525ce00994fc92df004ca77496d80264e024b4c0132381259600992c292c3004c962495d80264af21cfc013073d25660099250913f004c44f4957802644324aac013238d254e00991da929f004c8e1494d802646fa4a4c01322e900b6009802c80fb004c03e49478d165002411d5a5104622b242dc75510b5206640c82ea91cb00d447241ed8ede07b2320c0490c8125163a78c7885cf051c17346bb80921aea4a1c29f270d250601a8b1e879b1dbc1e648c58e425cfa0b1c65b1189025604a81628fbb03143ee493d8eb2484a49dc56f229d1b6e38086da926f03a48af4687824a1a1a499c3d52be924c60688b9e925b0dc44c845ef840a17ba1b0c57106c1100624c8400924f127cb35491f8ae642ea48cc66f2eb90aa615495fe922703a4b83490f81d24d2a484c0e92075240e074949a91ef03a4a5942d981d20b6216fc0e905bd0b6e07482da91e303a4a1b46df8dbe1b8437186dd27dd23ae074930091cb0a345bb48df841a564a46cc67326c9231e11b9678918b193498648bdaa6e45da453c73529f52286074915c90cf0a34bb0483f8e025372411c7052975203638293a48fdb1c04a5247e58e0258d23a2c71b2c5d1c1e380963e891b122c24646fdaada0002348c01307f608a4928468781c60412017c0ef0272046c8fe8171005d19f6ac695168cd303a48cd42f785ee4bea320c0c9114118f6189830b01f25952306c01302c253f488545c38096014422a85c30aee103c22b868d1236242c028804b08aa170c2bb840f099a18f42188545003e019c1d8892b0e26183231ec04b00a2133449784550b8615dc20784570ca619f431e86410a9a151439185b30a8627144ef880d288a124c4d1930512bd19062e18051009611542bb840f08ae1a4c3208545149119064978051009611542e18577081e115c34989f127ea234c43f943b1292133400f80670c82273c218860d0e260ec231ec92f0b86014402584550aee103c22b86532876133431e89430cd21c2451346698d9e1b2c37e876d06b6505440689ac8c7b01440258455125e170c2bb840f08ae194ca1d84cd0c7a151447086cb0d9e1bf4321876d101a0d6ca0a88f28c87150c4ef463d8dfa18342a2892a8c1b014402584550b8615dc20784cd086e50eca8d804b009a4dbc0b9817906fe06a422545c38c1a170c31e912f0a86272231ec5370c19171e2e3817e8c1b170c8978a030a7a272a302c7350ffd170ea53912f0b86178e29b85451425170e0258051099a019c02680630b8648343d145c780c2006405444fb80c60144026806709f5170e3b284fb8dba1b8cb2444cd8c8a192c22b44bd8dba1b8c27d44b98cea5112259c13502661d0a21ace35083e3e2220ec06300c206ba205c58720210f9e23992df08aa5684a304163802608f40b143dfacba4aac11484750d1a10142298a1f07de30921e0d65d255608a423a8673080a4f9c21880d7074600049cf827e85fb0bf437d43bf88a2113432f42dd81d20b721a2c4df26c50b9ea0781ae85c303a4138c2f3065d09be067915a848f04f4ac694310232047c27894868463186494a41e78026576a08ec0470022079a075ce551cda1cf4734406f806202e43d6406d828a5872035c43d0d5501a61fb8954807f21cc40a87210632569417385fb0c8500f600986f3247247b201dc0e905460b7a01cc16d027603d408c82d30d6a023c017c615225e059a00bc013009a49aa00ac02508165c44a938438802703ac0178013128a00e44a64013805e03ac4a684cd0e0e03ac0178013126601b400b81f900d224dc25991ad115e5822009c4cd00d203ac017893706be23ac009829d170a253418a86ff0072251495288c5117e232443991470f664bdc1c68947002a23dc19e86d50e8217ec1e087990352250200ac4cd00d203ac017893706be004c14e8b85062a253401c8945002a476201cc4cd00d203ac017893706be004c01e803f0fca1984337801511ee01acace402f805e01a4478402f923e00e446c802e80731334009803d007e19843f2883e805f133437f835f0462004c157803b007200bc01e959d244e231445f88c900d621cc8a387b304e209bc19e82890daa0a5c14c8b85062a)) (q (ReplayFast.packedGroup 6 0x106c7314b4d9d863ecc0ca8f6e964f43ac2108e66963f12ec7c648858d2e15d44424b038ada1e42432c15710ca451c9a9911696030de491a41e7828e03740f3403d8dee00f257fcfaf0f452bf601080b4800b00cc0024afb8ba245fa577d48729fd2b8e074934691530d744544a25a95a087c51244d1a47e0e34093813509a126060c5898095ab3a4c7cd818f1e7906fe0df81fc958b401c2108e409567034403e4829901a20a4631855d190d2a7e7f990b30b1a42ba544c5d1297d29c6202869308ad29be026804f0611297e895945093af013c10f807c936f06ec0ee491188fa11dc03e48a38c961914025805108b920a62af8b5e90333ecc7e1869f1f9120362ac85570aa6316a2edc64d0c8a176a3b3cf4b031e3a7a388c25f0882197a2f8c9b715c612ac29f8b00895717c4559871114de12ac2f88ab30ece2a24388834901d2546c29e8ac48ecf17c45598819160624444e68ae315fe1c6c190965711a221cc3b38aef0b6a228c56a47118ece2bbc2f88ab310322c0c3a689b715c6297c58089d7153e1c9c24a836b06d21c4457f832f15121e6c381831d05162bf43a296692c3e17ec57d88d1102a21cc406928f270a16d40f08ad5096a52bca3d8dbc86d303a414f83691051275e4db8ae310322c0c2f88ab30abe0a9452f8b010ece2bbc1b5835715fe275c32688d1288a21cc544853d06422b142da8a050ad22b5252fc9b72ed1275e2f88ab310322c0c4498a5f153d26de3b38aef0be2592c55949458d1a13aa3b3cbbd0be22acc40c8b030ece2b14a498b848ecf17c455989110a8e273458045f190322c0c2f88aef16e22b548978bbc8cdb1c6cb1145f18be22a2440c8b032cca2bfa2f8c5f10cda2c04338879b0ecd19b62f88339095620641bf837d15fe0a7434780e9160624441af863715c61d5c3368ac51232537c2048ad513661584a54466d8dfe2064581866d223e434445f8afb22264dfc8f88ad48be32bf42f888d1128a2b5457f887310322c0c31a8a9f15fa0ce4255837f169a473a4a2c945160214fc2a4976715c525164a288a38a7a2b142b48a048be32064581868124522b542f8855f225e2b8a2f8c81928a22c0a255c5f1160224444518ab309560a94bb4816112ae0d62451c5f116025da42f88b01114626dc2a48ac4936f153440c8b03277e158456a48a390322c0c2f88b0106be228cb6b8820914717c45938b008be3206458188a306b60dac1b68ab3151217c431b8ae3136e2b5439285610eea233c89496d7278d26de40c8b0311460d6c1b58ab30be218dc4a2cbff15c517c640c8b0311460dac559836d15122bbc1ad81a90be220b45c648a390322c0c48888a3158a5b645448aff128a2bbc29b8ae3139a5994559494590322c0c4518ac515fe1c6cb6c8a89237a12ac3cd89b715fa2b8cb328ab3174e544c538828103ba595c13988d11b42419481282b31289228ebb288a315fe1c0c40c8b030e3612ac3a68911139a2acc4db974f222237b4544854d0ac60a343ba8ad52e0623424dbc911139a2acc6798aff10322c0c3cd8afd2cca174c54488d1053a51140e588730c8a2b542da91cf062a180c16c90cf15f5228e2a18aee8c1b14647c344ab89562c0440c8b03153e26dc5448d130bb22acc1b1976910322c0c48889d702c218342a69137234619b456244ab953e206458188a309562bf454f89b715120c5c48889cd15c614dc1978aef0f3642824dbcb1f17962b8c29e853f158a5b6458048a3956618d457f44ab95fe12ac34e8a9f10322c0c31a8ab30e060c7439391b9119e1ebc580879d289653a48508a8906b65b2414f92ed291629c2255c81916062a7c39391b911a221cc31a8ab30e0658242fd9385063a2ddc57d8815119e1d3448885b515aa1cd44db8a89065e4c4c1458db903c2228ca5784ab28f642625bbc819160646e446888730e065bba40cc81916ee5cd45774b7796ee2e245598911139a2ef25c6c38d06422bfa5c4caff171a2e2457f88191f5e29c42a28b010f2a2bf4b7c8a892db2150c5624b8d8b9e2a7a5c4c5370ae62b8a58fcb1f1565206640c85730ada2b8c29b8aee964f1514577481990322acc5938aff266a2bec3998faf23ee29c457e861f0502180c139908a9033206454f83732b91206657f831d10322bbc96b8afd2992478c56a81110aae2e2240cd20114e21dbc95d92870dd620648968ae297133e5ca0990b4970b2b545b8cb7116ef15145804b7196ee2dc41b68a8896ef15e43b78b7117922a225b8c7250aaa1dd446888732aae2bfa5a7c28d06ba0cf25a6c5fb0c06512457d481995aa2c0c57f872d012e531457d81e30222480c18e8818964f2a7c58fc5cf15fd29be0b08ae294bf4d6c90c8a71125a2bea3d4c7a92c3d296e145874f092e295e08888a310264ed2529d11926824f1a525c703282121c6380887110e617143a081c5062a0b62523cf25057240c218cc3190e421d0a388c7690ed61b949eb46d18e220a343684a458aca267251fc079269928b68bf8a2d22b128ee26686c4946b1ffc5214a31851a260a516c617265128ae8db912b278d1c363868711172128a639c873723e9289650a82d9054207e2511c0e32ae5287e05c9408927700c406187bc8adf1274893856f0bde24ea50cc8390235275e0b089d6942b0a7416c4a11828a579a506c22105b11dc63b88c49119d) (q (ReplayFast.packedGroup 6 0x3843eacc2709f90f867b1901d03363ad2070c0e11b1a364499a869d0f2207ec6b7967483f7336c68e40e1912a335434e8d631b7622546c68d91266a48c43c886eb2dbe11f40fd84451aee5c8cb958123030e05fc04792ff069209846b3816710ee038469283e10faa4c44255cc5d09550f8667a8b9106de0abc1f087d5a16e407c84543e187c236b413b87b70faa04146cf47118e22024a0fdcd911b1a48c437596df0e661e4444a93351ade061c0bf83491ace25341bc96ff03f6502c6a84dbb87ee36ea6fdd46926c5358e6c688951b2216ac27e4cd5ab5605fa44acd8d1b224cd434e95c31aee335444a8d6325b533560a4851b07e61a746c68d91266a35dcae18db71bf636b425d869f21e9333606180c52105332e66a8ccc818f031c6654cd599aa39f47b643e187c20f6c8734dfb9e5e12ec8754df992f626046fbcf4d03223f1a6a6c3f70875314e20f841b1c7d2ece5d98ffc83fb314c6a641fb83fa22c40fd4d1f8f0e347a611cd99184633bc34f8cd29beb02ec0608e2a983f08dc60f4df3873a129a669ccd3202937be34f90ea9bdb10ec33c9311086e101c1d84deb837a07e26f3c125025e3de26c2cde72115314e6c28f09056a3c12063c0c718a5379e81f85e12101378634f90e29b43302ca10810a98cf36846f0818b18cd378674e81891d11377e75e8fad032a3da26e9cdc713be14e45094dcd8a722baa6e3c9cb144e36fe2a08a0299d332146744c879b3220640c48c8719da1a7c7cc4daf9b7e401266bcdaf19ad37067258e6d0d3e399a6dfd3191f7d36de6db8f0e84b3113412c4dbd8b2a515a6ddca3f0a3936de79c869f1e5d36c60c58ed89b5f32849674d0b9d56342c0c581891d0936b67878da5897641fa6d1ccd71b463a840c78f4c9b47062c0c48e8e9b433d7475781951f49367e78183891e3533b66768fb29b33459c7f14d97889e094c2fc4d8d8d3a36346c9d7350f4936462b684fc9b1f0abc1b74d8d8f2e13f26c5c4050cf210da56acad512f5362604480a8983f0de412082a7183d361e3238655086103fe37b86f501fd26464c882da9b0b353415d82b7204135fe71e8e39070638ea6bec3f32d2935be03d8d6e9af301d4038851a9aef0fec3138d6f80ee146a6b1cd63112935a6b4195f8912b22549e2851a9acf104c6914d65aac6112a6b1c25104aa36d468e4c3b871239325e8d5330b5d1d2667c8bd0837f086c0df47478c0e180c61d46cb8e8e1b2c3a44d5b93220b726acd0790712400a6abc2292389354e0dc81dc859f56fc16781669a1b4f946864d518d32099a6a7c95308ad3536811905505723c2a6a5c37327a93526547831d14f935161398a62915309cc4544d419ffe41d41c4909a8ff31fe477b8efb056a3bf269ecd411a7a3c8415c902e9a8334f415b82b51e0d32ee3329752996732ecb558cb29a7b40a478a82bb211d2536011894c9a4b00cc01b80311c6132860d48ca099bf337c6924d39831e3b5269bc3d12e6134d64a984529a63011c0228f4e99bf031c66f4d2599be032c0618e409a4700948d04bd58bfa181c5ea4d1f869a1bea68ec45507da33f268bcd870be1344e20284569a23426c7c182e520952536013816681ff03fc4a64d0f9f5e558a448c17302de2242685ce99031e3d12684c1931cf133e667c908f070e416a5e8cfdd17a23faa67ec69708b2115420683d099eb011467a4ad599fa2b52448c7f9112134160c481911f7934067ba818d1e7d33f61c48f6699f726dc0ee85bd0df533e61c2838920d533de1bb830880df01bc3e7941e99eb01240238f648ff31fe415b82b91f9d22464488efb056a3bda679cf77031e3b2a678c0cf0db133be7f18ec3031e3dba676cfe303123dba63cced9200a063c7c34b5f96be31e2650cca115e9333e0648cce99d739141c28e469567012c5594b5f96be062c0c48e6e96bf3bac0ca8e728897112c5af4ce99fc641cc1c2906299cf45cc960837899cb088411382d699bf337c06080c91c91337e71c80c51fb9332e6658ea3017238e266bcfa91d6a06547b14cd5831e06447604cd39dbe063c7c84cd18096033403e4ad593022b52667c0bb1dbd32863018ca0981b303473a4c0787e2301a666cea31ea2066c7f04ccb818202ec7144cc9835606b403e4cc58b16420a660c197211132d61398a6c980f0364603498b9316123a32cc6490cb210da652c27314ed324e1398a68990b09b46424c8d9ef23ee40ca8ecc990f3f0c80a81891f21321695f838707063fca63cce711de6063c77443e980a20fa403e4c6986da1e92633c18f1e913196106918098c7162c2c490fa9843013c6104c5d8c0e17f45834c5b91624d8a629c0bd0186389a624c0e30225308e7cc818f1dcd30864c8802d036e0b7a606c18f1dd9238613988e0980f0b3c2154bd38b7a191c37b937d05b90266024809897a30e0c7fb4bcd84c252b25dfc1492bcd2ef61ee93f085fb1e0c3cf411985fa04625cfcfef1fc22e661c18ffa972f467c07482fc97232e445cb8215040e41125cbcb912072082c8304b918412085c109903c971b411c1039062885b10b40544b89842e2efa5c2c5e907f64c825bbc25316e3086c0fc49af854a26ba5afcf431f3e063c74b444b8896062c0c48e8285fb136417e498192f626040c4818d1d1925ee5af898112f52d7e7488f3b03363e9a593cb27083e) (ReplayFast.packedGroup 6 0x28c2294c52912f22e8e2bb87a31a2d25e619d8529164219e432686450ea62f3c3d186e301d237b44bc8c9696431e8c3b54979947e057c0ad810b085a061a43ec10b12b914a62948577101a06a4a2f90168a530cec5e780e912f214a45fb8b7506ba2e8c63e452986762f3c3718c970ce221743a981a90aae140c80b887d0a521a3423a93e7195a41a4053947b08ae058c12f900092f30cec42e8753035225e4204868d08ea4f9c6569069014e51ec22b816304be40042c38ffe92f30cec3a9885d0ce22f3c3718c9703521564a2f887d9ff2405c800852906fe1a341269215046e21f47ef897907060e847f6844307960f14adc86c293571c2460b433ba94e0cec3d085450352406c410c50315b90ceea46897f0675203e11b97728677351c55889ab0676351ca468d5b15f2203c59088209ab7351c57b49ab9a8e2ac46a3833b291a2bdc57c854d1042053c0c181812c3635944d5834b1a9b1e7c6d1433b8676351ea46897f1a8d102e6fc840a9a8f37f46ad44899a9a351a241c489090601f26fec79f1a1e37b423a847f088606a44ae961b20363d8c80684c922f62fd42a38bde9b6f1aa46db4d6586fe35926fdd6a707063f6a6f6d0fd2036161c80a4d5b8f3e345a205cded0816405a68bcd171ab537e62bd857f0afa403a6f6c5890b1643e26dbc6b11b33036430c4d5ba03a16248804d4d8af615fc7fc4d479ff616248634d178af615fc80d4d0fa19216247fe4d0986761e7c4148577219532263548c8899f7192c32886c4967b1a3423a8b3d2555312e3448c4a99c319dcb2c4c4b98e2312a66bc0010842106c6704ca18a6e150c6184c158c9e191c60a86be99131ac432f442d81b210b2643cf3f1d2a063c7ce4c7187f60fdc3634c6987e63532616ca1b074a272a59ec87508ad2b56025805108a907d60fa802c854706a480142a1859e368a13ec27b04fa01f2120c2a1054609044e149818d1a5b04229497b985a0e94644494d8ce64cb245ecd430322387a428d1f30ec909ae6a38d74837f1a644428239037e09aa08cc1190d3a1e0688295bb243e147a3b3c41f1cb5095e12b90150afe43fa12bc57d0b164072126c24d04ae197a32cced91f0e06547df44d587ba5a42263c9532d7510c62188ead1eb606547d1443188623a6c0c78f468863062c0c48e86858326044bd876703223422052cdd50149046616081191baa16dc2dc869d25e631c42a28cb287c30f844a6966085830b0426f813f086204649ab95e51b3236342bf94a688630b0409f956e85834d5c1608431098d0b0621882c102321a7498888510232321c0b88db726225c0425d8b3c88634d5c34e81190cb21e0416095e510a2018c0a2814b0cee5c4445e81731b462804ab184d509b6113449e8df908620dbca148d5a917b19dca204781a622214232cc2c102322b5408c8d9928c210eca3a865907e6147c0a2817f225e51049d488bd0cee32843c08d2295ab05cc643498b9aee10ea160c69d07ee0b0451f851e858344bca4683f702321a741b593110cf20b04add9357225e4ea456a81731a460ec44c54ad59402111c66b47818692438a160c61f274e087c8ea411982321bd42db86e90d3a31a437086ef19f63b44add946300020e8c2dc861f1a2e3284b124119a25e4d5c34e87a3107256ec34e87a30e621d5463487830f0237b43d28ed105820dac3b08b3302fe186408c8ad50eaa343c2028ce682331cc43aa813f290e0462052c9e71851005605280148c7b1be431e4def9d023a9a453c5ef114d35661368d58988b4d7c6224c5ba5ba316a6a5c0c3014526060a78980879b1cc41e64bd197a237ba057c56d015d31260928c48910b1ccc6a5440d881a22126fcc407264d2d263468b4880d316740344de1827648b2493c40d124d18b6380862c93671d5c4d949a98eae26a244cc757113126fe39a89be94bf378486c433f94be0cfa501c5e3144e14fc5014df787e6003a6c8cf371b2242d26f7c6550c9e11626f6c75f0f4936ee0b9898a967b43d46f7907e96632cc429b854516712cc6598853f1679367e6cc8819031650ba6c8c2b9206d363687f924b2111361632e81c312a535de98883f31bda5c026b3cabd0b9e2aa26acc6510cba4ad44704b9997323fba44acd59213d1d1e3a388949ac70e8c000826304be109a692d1b9237609a266dccdb1cbe106c7324cdb883e10848744c538c8a19341324ac598a62b1266ad6210701332e1398a6a98bb05842bb4c45a95a0804613c2a105b1308e1a6837c9723106c20f8e588823525435241fb8cc617c2046c69d1b1a364499a808d028a586c91887910d2e1b7427e8d791aee571c28d89ed1a3a0fcc51b92df0c96104420780b52402095413097230eca05a40ba81fb103128065008fa91ec6065c80e4a019bee06240c68f96912b311461f47d58ed21dac36e8a0083f72c9c5f588950faa07ea44ad103032e3e623eac69f0a7e361461641fb9f22065c87f40e182e233a2046cd8d1b2237ec44a8d8d1b221f54070808d01ae22546c68d91266a1a7434b81fb0b560fdc1a59151015107ee6dd81fa929b064c0c88e8e811b253404680e1069636446c680e1112a332c5c88d8d1b2222546fc494d9b1a36440708895266a1a742d5946728b2321c6118d0f02e625325c8c1732d1e0f820fdd33503f61e424a6d5f919d1038644a8d8d1b22)))) (q (q (ReplayFast.packedGroup 6 0x193c32385b90b76361c009928901ca54ccb7f83ed10be1bf4289800317a20dec6b88d6b1a5a0af420d8467008a1b0cae5827d109603445ca87bb130e34ca1bdc0010746361c5e88003006e193c32388bd057a1a7436195cb04fa206c0689745172a34bc4c38cd71a66491c70881911a750c0e2dc85b70e8e30f45ad8c4281cb195432780e508a508464bd85ff18550396009864f0c8e027c2c986bf00020e8c6c389e700ff0af497940138002027c2bc80370c9e19542db86470b72372430f83fb0d8a357c34e95b9184a164c101821f002635ac6ae83dd1b8a011c42587bb1a66217c2294013813e16e42db8dc907f6309410f82032b72357c00083a31b0e15e401b801310be34cc6978bd10696335c25d837b01ca14ec0c484d51a75004e04f83fb184a087c10180770c9e16e42db861f0c8e372436285932b721a742bc82111c021bd46af80010dd2146c27f8d9b09760dec0bd801319ae01fc1818001006e11bc42588490f761f1409995e319b1027e455847b1156000432786470b4e027c37783ef0d86015c37b8d6d000212d41d346f78dde01e437b43a79a7e063c0c48de519fe096c6aa43959a86063c681409f800235b445580570c8e193c2bc8e050d3a369c36180012b96027c25a8e0d1c32380c6c0841b072a17041d34dc5883611ba6d3c0010b6e16e4ab48da71adb12d46b64da7800212d46d383870712375c6e38dc49ce3106c70646f781da0bfa377c6e90dee1bbc2dc86e10ad2218237ec6f522590af62db85b9057a1bf42a4853f185539be0008e1d896a3862455c8ab1c0b387400045af809601442d74b57994e3584028804d0b6e16e44f98a3314822d6c5ab4aff95fe0a026e9c0df07ee261a6e3c22b1c0930b66e38dd324c6151c4e44643800216dc3218c2c9c2b106c70a4d19800212ec68c4e1d896a3872734c41b1cd1380600083d507ba3802736c17b0ff939a6aa68c4c9ccf13bc08f4d5f813e35ac0658d5e93df00042db89c5074a27ba686d3e51a1a2a42732c22505b134be02380451a5d23be34d88ee9aff019c030848e987719c4a714a1d987635fa50dcaf5143617fc50e4d6180ce01946124d339a6635840948d2c9a67049c0998d329acf359c58a4e0f8d16383a731d4cd1c1d398667d97549cbf1134346844710ea1b1272ec64d037a0802718c6250d852e367188b8c990f321c72e8ea5032a3d4a72ec18b031239fa189c313061939663dd87d1015933ce6798ff09ca73f9c1728fd29c9f43242c390c496332c643b24e0f8d8e51943624c979c1e437a63ec6732ced28c664b8c7d14623fb2726c5b90eae103c9ed411982320232724c739061d1d0e38d94c70e850e9e1ee83a708dd026610580989c5f19e4b65427987c609e2100c20103f135ee326928c84631a34a1e86c4840308c41004d358bda35ea2bec57f0afa3faa670c033006238ba652cca5161925a627b805112d113e636e86e309f10746a6c802d03a2116a26bc4e109ad1cf639e891c996f1a7c2374c97826a325a659ca7f151e173c53e46a78b721a9a4dbc72724ba47720ddc9b70376338259fc6030c0e2cfa5b9cd4515192d465a8831d16e52ede18b8321176d294e0a78a5297871c6c190828d2446514a5bfc3172b6d0c66382831885c3125c1704b5380560f42404c80916a60c745bf4b9d8dfe1c2c5b94b59922234d20fac737110256cc1e581f4949f1214339843690130c8440448798c0e17c2404cb7f062e2f0a2d9cacb0c6a2a5a24dc6710f361d9224ccf37097643ca16ec29d05b90d0ea30843b23ea4b7a15eccb3196d08ce37f8232846b2d6431a8b9c84670a44527935d235a130c40988c48023180c38e85b30ea21c14190828d2c46391c43c88af0932126c894880906860af411a82330021391e38294c29c8b46348fa8b48807f0a2c01f4313ad0a0c4a720c3e52d2138fe95285f09c7b08e413f4c4b98961b126fcd5250eed291e5239092973f37e45cf406f847a0aac0e14043808601ba71cc64b0ca21afa71ad3252ea9297e52f907c9ab7356c8014df99bf2424c1c4906e9c6735cc7cf4c638af6318a718c209042640fa716cdf501723ad2714ca3f2939389e109821521293896285850316e5187616683368c37187430d807c9c4306e4b0c4e1f87e25a52042c083010a38aa70bc0dd22b5190e2a286429c1f161c86c4e0b853a0b6a704d31120f537f684e9001071241da6fdc24d06fd37e61c3838520bd356e6ad8d059a0a3d0a6e6c64d0ca61b0a6b9c1971ead35966fd8ff499d7481483e4c3b99d60e1c61d4d5b83123e126a3ced71f0a063c8014b4b969612d425b8f1e9a130ed41d9807b2b1d325e0958c969947085ca274c97826e3d4a63ec133024e3dca631d0850b123f825fbc5451b9a328a406c80d0b0e16247ff4bd781d252c25d1cc632026161c80c4b9981b23622518c1291ebd0fae1f883eb0741203686b858b200114a62e78bd68677193413342a3854627ac294833b05461b84323876d1a110cee15186e10c8e1db419d8001074632b415186e10c8e1db42948c2886771e8419d452993ce0a8a19dce1d0b1235ca170c68122861492151d4a714622e8c19d8529146219c43b58bcf15c61d4c37186dd101a15dc0d4840b202e1aa435e8fe105462e64170832f281e185404982c102b24fbc25b8f00946325fc29449798ea2) (q (ReplayFast.packedGroup 6 0x476b628c3d0b621c944ea89cd185e156c1b5877511a21d3424b8b0d0e02496414488cf239220544e8876f15c621041b48661029e05740ac88eb080214942fd85ff0c1e100c62181f5175e0e0418e811105260a54121811d05d504860908b47168a2b243389444968f04845a38b45097221e45654b5786da2f225a3cabf0e4a46e44688873239e2b2a5a2ca8116fe2afa090cabf0ac21c943b78be9277a23444398b4516ba03a41b68121179d2d165f48b57223104865f480e90972126c5ab8be50a1a2f9a07bc12101ee2f825a1d3f924d1219624b855d10c9131e2638aa296830e8c41f4b3f967e2d6c5a28607168d2cfe5a18b3f168131d6239864d2d9652ac053947b02c531b61fd8e39146d318e85a8ff303223de259ecb3d140130ae6388e0e8c8730ac3214c479efe432c0c88ffc9857157c2b08c54984b438480281911f0d0c2e372830a982b2f1464d85cf17f92fde074961497d7091c63c4be1a3fa53d416d4bdfad525864b4e82d897af19bc30d86be97a70d8c5424bd18c4a1afa5e1c36316cd2f0625081f304f92ef65fd8b0d0b9e2f025dbc367121d2e5e349933929e20f3c65784a112a52e5639093b2970b32d45734b7f86ba1b425b8cc93159116ce2d98aaa96af2fa42828bde96a3490c2e94b3da5fe0f8226bcbab07c1000600084d696670004ae74b2b800237ea577c001220d203e000880e94b7000459e4a3d8002366251ac0011911286e0008bd693eb00046db424180020902126c001049910b6000842c93df0004ae8471180021c4212cc00104b127ae0008b9693cf000467349e180022bba30cc0010c3119f6000867c848f0004123406b800201aa213c001084d0efe00083be927b000449e49c380025daa42dc00110b5072e00081ca90eb000443a497b80022cca4b4c00113852426000939e91ef000493f48bd8002378a455c00124292246000906890df0004484408b8002022a279c00109e5217e00095a68d570004355481b8002521a3fec00127551e9e00091788dfb000447b40938002024a37dc00123251bde000919c8deb00048b546ef8002462232fc0010cbd1ba600086fa8dc32b24b0f8a968cab045c4b445bd8b7a2c32323c0010d1a193432e86468c9f193432986be8c8f397c22b45c196562c322d7c5af0b81190e64c855d18e918f620796ba8c4700043aa8d1e8b8331ec2ae8c9e8b7b32645e0863517f516eea3692f48b7309cc1c845b787761e9a2d7c55f2e8114ee29d8eb103260644745453b9dc2405a26ad4491569131e18e8b0c83cb356c0f28d051c6511ae5db8b5084032dc4100442387ca32da1d3c35d17850b862ad82e0872b0d745bf437b9c6a1152181c50118c50af62bc8bf684fb2b54263424b849639720ddc6e5037508463cb886e83cb06346b941cd813638b2001c079000503fe2ab936681cb1bac31e40a58846387a04fc03103c901fe0198bbc80af1cb452d40378d26365a009c16b1121000e03d8b848003004c0338063006e147c00186470dc200043b6817700ad00060098037000600041d1864314061ff40b59216806f004c00180370b2a167c56a40378026027c01b4013800600041d186550c8e1b8400980ff00fe1db4b19817708720294072407f800601fc0a480132ade279c00980010746361c61440ff800601fc0a480132bc901fe02b89e70026000c00083a3039901a609d949c8027000c000864f0c8e01a4009806913ce000c00086470dc201fc25a805719c605dc0b484210eda27ac6aa8dd717d60d7c29f8be080ff000c0ba805680d3000c00083a31b0e168c2cf8e04802716842cf80690d7e385400940698b7216dc30f80030b42167c1fd8c14800700041d185b70b7216f40348065009e01446b08003254635c451781d92a89000e0348d6100c60194033800300020e8c2db86470b7216f403f8a1b0b124df428f8d6100a2013c00085b70b72360468a85c1145d01fe0348d61009a012c1ca4069800600041d1807f00d2361c1fb8c6d00d200041d18c4700fe361c1fb87fd0006191c370821126d6147c2fd814b027e2f4c07f89f502e61db46868d18842300049b589e101cb12ec69340698006029403f800309fa4dac4f08d7101ca384c1fb851f225e052c6148dd500d2548a072c58b294d01fe00180010746191c370807f294e03943fe85450a6e015c8ff9217042205ec3b642118b6e16e464d8c7f0bfe323a072c00300fe0296a538543000216dc2dc8537014a279c10840a593ce328203fce6f00020e8c2db85b90c3e32b4001807f08d6029203fc0032a56529a001c6e90dea000c03f809f0b22039204fc0010b6e1b8413e8485013e15241d2849b147909f66b08051009e0004374864f16ae39bc31184b51a2a28d2072d2b926c100de00083a31b0e00dc04fc0511ac2329c4f7804f0b7227644e785051a2901fe2d7800380020e8c2db86470b721b84001876d1baa126c30f807f0b3a39bc02b809f1cda0c0a04fc057000212d4210817b19c501fe0018dd50dc2126c323876d00fe164c04f80010746361c181841b19ae12ec0bd8d20813f16e42db861f0c9e19546b8845310be22f203fc001000616e42db86e10936187c70e80010746361c1818037896a39c2001c003013e11ec00083a30c8e52ac2ce85910caa1bd4296807e80270c0c9794003813e15e400080370746) (ReplayFast.packedGroup 6 0x136428884e509821654844859f210615e46d9907d0332523c76186e9019e03a48cf8f0f097641fc0048e4b2b42568c007411f825a421c2ca90890b3e420c12f8f6f027e01342bc8db305a63ecc29182ef1e1e00cca7f811f004e03e44ce907d16660c0417980e9207e2e34831800b008e0c1415b82b920e6409c0bc88f11c96422c20f8ccd1c810c165b7856117050bbe12f961b1edd04b612f8f6f096e3c3cb0d84b71e1e1404096425f81c215e412f82ef063e421c1828f0f21060f8c7d981751c963334041841f2c050c161778fb3096e0c14843431f85de3ecc182c59519810bbe177907f04be05a478784b7210e16541f9830502d61ad434d800f080a10cc1f3430582d23c3c25b90870b2a42240cd8ec285df05a425d8f0e84bf1664844859f210e12dc787819702d23eca096d087096a41fc6d9809b1fc605040968f6f01da47f48c7919f143605dc274849f0b4a41f41f88993045a08161d881ff83aa2852096c09b1fc605a47d981970ad24222070cfe30137097c725809b034203846768cef1ede0644844844721060bbc36f804520fa04b4182841f2302080c0a180ef28e2042c81380e9040a40fc1788d8304c207fc2178b010aea37cc3114305863e06a412f8e4b034203846768cef060a3dbc0c89089088e420c17786df008a04b420f9690863f080c18f434585e22f3218fc0e11ede3c3c0d4825f1c96026c0d08cef03224224223908305de1b7c20f84b7210e0c7c34382af234d0c7e3ec884308cd097e07081a119de41f46768db3019a5684ab1816f04be3c3c6c484271b49026e0d080e119da33a404d81731c95026e0708f6f032242240d08cef19da0c141a28ce920fa0d240b88f0f20c6111c84182ef0dbe0114096809b083e0c7c25b87bd210e1f646d686871aee363a18fc31f284e119a1a2c1a101c233bc7b781912112111c6624305806600c4787816f1c950bbe1eb844f210103860d082ef068a42240c68fb320fa03d411680e1060a421a1a2c2ef210e0d1427484f1060a36cc8fe8a1b233d0d1617790872c360c1625b8f0e85df04b46d9813f05de14b483e90632b62565426f83452b1a3ecc01380ed060a0c0450d818b1e1e2e347618033088e113c84190810c821f64acc90271ade075a36fc0c9088e420a296d07d05de04fc8448193031a3b0c7d980f524de4edca1a84d90a5a558c89783712d1514b684084c12112064c761818d1f66023c0d08e4b19d206a41a481670a5a1104004908285df41f4a09961109be3ecc0c69088825b36cc09a8133024e04b484390631ede3c3c8fe80ed2c360bec17786df09b21ba2440c1a9294d21ae85882b71e6116162c690b08b0716142c190aa90ab0684669858d10a921668c18c3a90271a4c8ea865f239a37aa3f6c55d157d1cb63968a5686b30d640b694d08fcf11ecba147a9942614f44ef47298a7e2792383c04d1b451bf606b94e08dc30fec03e822b1e59183675c82e51d1d179e0888b94885f1a5c2178ecf2dbd16ce40d91a88a9f4a1c2b6808d0b51148623d856d0b5512ce2598325071912462b085b527f24ef21dcc04d255d0cc6345950685d70d7c4d542e990ba17c20cec27314d20cc45678699033a0ba456084912e390ba60ce8331159e4a1c1988acf0a421a741dc419d833a2a5c1398a6906622b3c55f811105d62b042a782e915560dd430693ce85d3157424b872d02220a440ab93a30fce204c899838905d1153e1988491959e1a741dc82eb85d62aac0ce8a970b9e2b2a175c27314d20cc456781610ae647aa0cec27314d20cc4567869904da3ebc458819d155608e495b960d0eaa15b41df8ac30ec20baa0cec27314d20cc4567837711621a740ce8fd9077307b4565419d84e629a41988acf0b662a0437086fd09223ebc2a6837711ea23e413b8275157e03940f081f7158e19fc2b6857315862b040d4854f0772067444485e51595067643587e90a4a06740cf8403021e39622a7c7290bce2b2c44488590a9d1b861bb87330dc116ce1988acf04e629a41bb88b10e660d742d993c70dc3055c6558ac08b670cc456788cb228e2324416944b159a1e5c565912315850cc63408881157e1b8455585b315020d741468637158212741988a970f52053c5158df90e46153438347a986ba18dc8938ac086630a341ae8681062e590c3d489b7105a0cc22d9c881157e16cc0e58ac1092a1b84555868111f209d4915863702ae157c467838306be4e8429293a3159a100420186d5097223942f887ed159516ce37085b28e17055c24a855f27451c1e2f78ac68dc309cc534869d0e162e9c54b86e111a221cc56596c50e0e17c2385c27314d21a745668cbb168a2a043858363289622fc88986e1125a43445634b45acce274629f8ac09103220456184c1023a32ec56687250d0214fc3848ac11056592c555488189820474175c545159904861908d48823b0bac55f811d02425b144408bb1175a1414286488182425b1408e8ba713a107d6440805103e9274656585f12c9a29a2175cabf0e4a04748dc88d110e6462c565429599aa0d52149cabf0aaa15e408e869d02420dac3b787a30a0613f48808c050aed04760908abf023a0dac33887250e761db4571879b0dc61b94a538ba50aaa1dd446888730a6e2d9c88d8c30823b1c944ea89cd185e156c3ba88d110e62c3408e913116d5))) (q (ReplayFast.packedGroup 6 0x21cc25791e9149112be25794452c4625c2257c01d00ca1e6c5208607145e19d438984b921191276028804d07725bd424e94df136213fc4ec86350e722622250c321190d114e028804f0d1257aa218c0510096013421842ef809601342258da305fa0b0212ec69d00c20194121827305dd07ce0c19719030d044e3cb9334819b3c44680819103123eda058c7350d2647542b793a902261ffc10f83fb03e64b7c28985cb122201f42a5929908a6511c05880cd019e034467d95f9070222546a08b91012e157c56041f383e64de409f84ae83e74ea4af284a10de2475439a86930ffe044c038825d08a61154325895303e6024a12ec6e3275215bc12e86c90d6e1abc3b28c2884bb1bc437193a923aa1a4cb498a3f080a19dc22e865f04ba204a2e5c11327520fec8ea821f0e6a1a4c3ff92df0a264e9c488807d08a61154a23864b0162229ca5686e30bb9044e9d491d5043e1cd434987ff27be17bc08984a10a262d622d9d3a923aa087c1dc811512222e5a2bfc28117ba026a297c6171b6914b618e8317151d149e1b68a8e81b303640544303860642142bf8fde868711cc1a144f18a8a529a274c04b00a22b549dd8d7e89cb519cafc44d98ace14c429786510dd65302246d735085d10ce5fc90de87b747f40c243d98ea632b4448847507be51ec32343d58ab240721c1c5592e150cce2078c730d1a21d494b431f9ffe34e47c1430583525152172c7fb293a48b471842e1a67a0df212fc213042e1a8a105d0051b623efa0edcfb51ee2065476241cd8ea619c44b441b1a6924f84398881a833316cc27293628227479435340e787fe0b82050c0f5269102662d685ab0dde57da042c04d010a3b4c0738099063e39da04cc0e701320214769804d1b4631e41a489b10141039e0738ecd00c2456c0428ed302da3a840268e8f02ee39dc0cb81131dc902660428ed3009a3a3c04c817702da39dc75081971dca1074089c595014312dc7714099809a0ce40738ecd00c6018403280671b460f8463c82cf0a4e0cd40738ecd00c6019468382f514360cda042c11306be028404c8eb5010a05d473b816b00c6018403288f318ae12ec71e82391db6026c4708c071af6246a094d2cd0135044e0508c0b1255028604c8eb5010a05d473b804f1d720134747801d00ca27f426c4085822659bc71580991d6a044c0948edb084205a4750808501ce3b340278eb9055e0b340508eb68253026475a811302d23a840428e2b01ce3b340278eb9003e019c09482af059a3adc1d68417014104a6b3781139c560d6c0738ecd00a23b740278eb9009a3a3c031801d1cee27f475b812902263e840ed91551dce17848b885f712e20d8c5244113803e019c1d88e77009a3a3c15786870fb221340278eb913fa3adc09280991d6a014476e806505aa16fc2e88ee7041617841ed893b0c22026c051c69d2da1026600e8065013213640278eb90132013474789fd05c902660318065014639dc04c8df5199e301c0944099855e013474780a31cee1a1c3ec8033024e014476e804f1d72007c04c8ee702263adca14812989763b6a089c2af009a3a3c0518e770d0e1f643f8804f27e63ae2051c2af009a3a3c09380e71d9a014476e804f1d72007c03382cd1d6e04a40898e2b27e625043f783d50f8e3b6ca1c80a2822701340d08112825306840268df5022705bc6d140e7809e0134747860d060a0ccc073825f1ced039e2198e2b00620c140288edd00c6007c032806702263ad40e680e707b60f541eb83d91dce3b6c76f8ee3075a50a417c84171d6e16fc0d8848d2bc9039e182804f009a3ae474781290332039c1c28ea102e23b4a089ce2b060a013c026860d1d720824747812900c60b540bb81691da63a840cb80e71dca044c3ef8383013648b42cc85951dbe3b8c1f185ca886705d40bd84331d690cce00e8065055e0ccc26cc1d71d6d127e1c1809a88670e147694333809a0ae415a8e771da605dc18fc1711b450c160268e8f00a23b742648ee309824d82172d66f1ced06c60278eb903620134747806100ca18341728e772cde0abcac387eb0fde1fdc3e38d291a96090c177c28501350b9615c825f986e31220ccc20905ca2662070c3e3026e1ee205bce390951026e12f80e101363f8c0cc80b7169a09c60678141035d0666787809b03323f8a12fc09b1fc605a4787819981c212dc9ab908682630354a31412d828a586c8fe80ed233e463c26c8a1a823f584467440b987de34d42f68b52816f047c787813b01c233c416a8ec320fa1b643fd949d01aa50348418e4b20c604bc05b8fb324de0c045c680b92b76421a05bc0e119e21b6476180d51c9602dc3e38a1e816f047c787907d01c21feca069063025e1b6409d949d210602dc67882d500661f5c5c495991076422c81382af1b5a1744ac8411f823e418c6d980ed027641f4a7f91fd231e05d44f583011c96421c81f8b8d026e011c09840b9817200c40964131806204ec07086d9293a02dc06790831d8604b69458332823f03b409640e184be3dbc070811f210e04c478780ed026e418c096c22d20f9047e83e80e104be3dbca47811f2c36504c787812f20c5047e070825f1ede36cc27284d90dd203a48cf8f0f025e09c483140e181c204b4843859f0b2a097c7b7811f09c606647d9803908a9066612f8f6f025a421c08f84e32102) (q (ReplayFast.packedGroup 6 0x144025804d010a4c240c78f95096a3e32148c9e50a7e27ea142c47300810976b2f853f101107a6031806100360dac605920710f9059e17288a30ec90546028804f0d6e5c5200ec92f02a2007404b81e900c60184028801b0032012c02684e9123e1e0c0b381af089507a603180610f3206bc3ca805100360064025891f02ce0bba00ec1510082007403282d104ba0a4414f836703d21d6c14286b10d6e2fdc9be806300c206bc020801f2ba6591450142858522014400d801f009613a448f877b0aea129c43741e9852207a4168804100c60184025804d00ca019c0d782a1091e13a414296d90f064b3460042a180c601840d79369009e01943ca8a27133610c452c8335063a06a47e8429185a20194031832d00c206bc476804b009a0c7a12ec09702a3054449782a104ba07a40328061050a0ff448d41e986ea07a212ec31b054209741ad800b1256018403282871236013c0258665013623846a888f311da08bc791425d84ba0c6c15083bb133626f42e78a5884bb010418d82a107764da422f8051009a0974b2384a1011a0a441af8985134e04447c78f950ada48ca148c04b010a0144027804d2092430c7bf90c9099227c44d3898d0cfe17840ca829117de0baa250c01b003201344ca89b513e60d7c257811102ce282c0ab8f4084bb4da4027825d148226544a589b503c60d7c824425d84ba24e41af837921790eee45884a10a3a0d7c1dd451d94aa09744a844a180c20194458828500360064025804d095e059c2508ddf136a09cc49c44af809601342b3971e8943006c00c81671f76055c505825d127d114e2cc845288af16646d1445380961c1a18dc2a100c201941438051009e012c2b687912816002c3ea8d5125cd0b9603180670b220c6a150c47b0081092619b824882a324bc020806100a2012c0338151123e0b9424782a10bc6289a150c06300c2012c026806500ce481c15042e580a2012c48f869726d21d54020806300c2006c032806708ea30b460593110ce21cec51e810b05ca0dac167817e854306bc15041518eb60144025891f1405010602081511236012c0308051009e0194143809b11de2382218c9511492078c4cd42d18e660dcc16843fd91c2026a0f4c1e90bb622f21ddc93904ba26d20a8c151009601442a6845486374cc428d4155956a26140f1893882a30544020806300a2012c026806715aa1a3490697551476103c0aa84570ada15d4916851d06364c2442a83ba86372afc4f2853913d1055602580512eaa103c3468a3b06f62b54906806500ce0554988831b26d218920aac06300a201340338a610ada15d4513922d0a3a4c2c4fd415180821a7456a920d009601441bd85fb2eaa103c0aa8151141e14f44ec4151a77a1c6c38188d110e61cfc3d488d110e65ccc8e78150846714f45094155809601441bd868d099a013c0328067262218942fc86dd0ec9010602081550eb608cc3cf42d1854a3d62119c15500822b541fe806300c206bc2b8804b0ef61e0c3aa804d00ce0b4428e8a6f089605844068af513d226b4119898e85a3018c0328335066e0b4450d43fd808205543ad87a5241a30b21ddcdbf13950c7e29689fe82ab010456a8155063e1e7c513806300c2019c3c181af035215d428e89fb0a0e400218fc31f0f2a01042e1431f863e0144025891f03d90c7e02087a2851f4a4c38d8b4284930ec4124415582aa2b5402087a300a2012c3c1877f15ea2c3414784611a262762147c06300c2012c02681af063d0556028804b241a5d544ec840f0a7a283a020c04102aa0a3c586879b14b10a3e020815515aa114c04b854d2432233c8e488d110e6166c03180510096013403285650ad213341478a55142627ecbaa83fd0cba54240a78157137a315c19b84a112f90a3ea2285df003a01943cd897506424bdc5198675051d055603284530bbe2b5404b80670d3a189c020854d2432234c93988d10e461d342cd806300a2012c2b28569099a055450789f714b2125ca228a8f066e0eec51c86630bfa260c3879489095d0eeea22801d00ca0a3e389908c82ab2b542b48453012e153490c88d110e6180c8e788fe8083025c3ad876f2e722b5402081518aca15a44f989e5241a15044e2404195aa01042a08565120d010656a856500820ff4028804b2eaa152a020cad508a6025c2a69219119e4724468874d0b3615e4028804b0b9627544ec97550dfe19744e488db0082012c02684972a12053c218815502ae054463383bb08ca212c4d1939d0f560a3c62b895e8b97483448d454b8a7e282a257c04b009a33ca22bd20d095e285a229cad508a6115a257c54113c5114e3cc879b0b36164c0318051009e019425784532e2a1a2430b83350d721814028804f003e012c02680670aca483447783af07021ea46fe8729096a3e02257ca490aca48345048541139d115e56a8051009e012c0328067095e4da422b8a5d0aca29c43498a1713c657ac2fa86290a82267c53096c50b9e270222bcad50a96248c028804f00960194033871b08ae29542b284cd0d26282ca2295eb0bf217d4314965712ea265436e885d0b96234222bc051009629c422b45cb86b62d9222bc54d2526234c43f8051009e012c2b486930bea115c2fd85cb023a277a2e5c6671ab209a22a5d36923d112be2a6805100962904521856d099a293438d929311a2) (ReplayFast.packedGroup 6 0x21ecb3b83ab014e01822e1c6712e761e6c941822926221f9c24e953e89ff059c27f42f185e228522d9c69d04e62cfa2cbcbe52cca2da22c6d66517f5147628e81848b1311e40304585924e00b21eac1a907a9055615287fd061e06dc0aa42fb853a03a4b0d89ef05f60b6a00bc22b002d01360268fed1fd616047f745838e9237f42c68d6488332f1c20c8c9c895f0714257454b8e364ef49fc8a4a8a5f1ce450d451d8356042a27dd21105ce3f7a279c0d30e2113a69478b3b227d13263ca88b0897b35ec0f394f2895f0a341ae905110cd12967d7859b116112861e78569093a16cc27b449d8ad202c2247c281013502c61e780b0890f194c32680d30125120eb3e95ab094a5d4222bc2730135114e1b593908033006437041cd80320732225c01917ad10c600c8dd283cf00640f3442b8032353a0e8c01903a1107600c861a8547006415142418032090220ac0191b09104600c8990880f006466443fd803224421dec01914890eee00c87e0812b006404a403d803200f21dcc0190d210ec600c8cdc875b00644ee439f803227321cec019138d0e0e00c83bc868f00644dd433180321052196c01913650c7e00c89ae863700644d442ef80322682172c019090d0b4600c8898859f00644ce42a18032265a148c019130d0a1600c95a8849700644bf4249803225da119c01912dd080600c920883d300644b64167803225920b2c01912c1055600c839e82a300644ac40d98032227a042c01912ad01f600c895480cf00644a940658032253a031c019230900b600c802c80c3006403e404b803219cc3aa80e90082012c3c1877b10de25cc030938909e611d4253839b2415018600c83671285012e339868b0eaa0cc4025939300c25ab404992ac80c3012c9c9806100c64ab4ab18e4480c7012c9c9868b0f2621bc1988755073a224400c829f01d208fc11e8347005a1bec16d40618032012c14f80e90eaa258444840519ca63d5a026c5830b0a42b2025c0410efa4e2c02087990e62529c27e84750efa19cc32e8437081605ac9c4404186ce006414f93c125560104833868b0e6203a44b687552d52532437a93b100965a742fc8a2529ed010600c829f27821a2c9d88673008251fc1ab82012d522f7c32e969d0a5e0b64110827f0906543c02e86be80830064020829f01d219cc3458755069e059432f840700961cbc8b084f3094d012e3aa868b0ce60d3c32f840711ee0a7c9e093b1003219ccb54969d05b60b640778221005a09fc24181d300ea2f42020c68b2762478c3398755080a296c4e183670eaa224411e824b2cba0fbc955867300821cbc4664041853e03a43aa88610a5e2f7a00fc1911d510076345865e80371a042084019803a02140308019003627ec06c82910a7e1524a8582a08037021403080410096013400f845700960104042806100a2013427b859f0581006604280410036006400fc59d0b2e0ee200dc085003a0184020801b009601342d185970581006e03380630a3627dc00d801f00ca302c988810b0492258a00cc0850082054433c80190b32228a0a8c08500820144026876505ca12f2027d101246643da00ec085008211cc06c806100c6006c0a882ef0216171c042804105de059c451801d0ede018c027804d00ca168c60997250dba1b9419b830f06fa5c844914151810a01042398151050a1ea206cc08500c201042cb845280330184020806300360064605810b01b205fa0a8c08500c25b3a042c06300825274042806103d20104031801b0032012c026810b16be05fc25d842b1a150216030801d0ede012c026841d1a990186042815100c205540f4c233008101860a8808500c225ac4ad81610a6e259a030c151010a07a416789ad00c2150c4d14061810a00743b7920d00c10b3e0f496c51f42018c0428041293a0dac0b0801d0ede006c0328067066e2f3c28f84fb0216529c2bb88290ff2291c2c4886a82ab0b3c0aa41e9810a07a4167c161140507a60a8808502ab4e0c4de4151803a02143b7815502a207a4030c7a30cf20104030801f00ce4c448de83b11b7507a69068151829e0b3c00e81e91196235c0aa8085008235fc33881510eca529c27d82938a860a4a0a8c01d23ae01040a88914859f021402081550467302cb6c94450d6235fa0aac085121600740a783831255021600e804100a20134042815502ce13dc119871b0e4a27da119c041010a055411988a305de0b3c2d1801d06361584168431b80a2012ca05806500c60cdc0268f67003a1dbc6a38775119e44a418d896702c222ac1bf431b829e0c849e38a0f02c226e2177c8a328890b46119879b00a20134020816709ee053c00e89f713e6279438d868102c2269c4518a2b288a258a167c155010a0104028804d02ce13dc00e84730a7a0472119c04102ce16a40b688a30ed5059e2ce816682ab02140aa804108e608cc29f8549054300744e4849d157d08ce4fd89df225e08ca0aac14f003a01040aa816108f611cc1428a1314aa039c4ef42858a7e0a120aac085054213040a7801d0ede0144027804b1146502c89688ab1c9a1be4375837f226a1584027904d08625c2c0aa42a180c601840328067059d0a162a489c883d34f1c47440858aca01042cc859700c601840328067059e07a41428569010a27944fd8541157d021602085970b32164400f8067075a))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec86083f32b81017e7fe80091efe2ecc0c8844721950126024807f0092017c86280dd028200247bf81972be2432a02fc04900123dfc04c8fbb00be033c0ca8ed280bf017c76980991f7600240ca8f7e80bf017c04c8fbb08be01cc02480bb0b2a05d45088e57218210ec5938083018a0f74af18abf0f8a01242ca81751cae00c40a080091efe011408787b7040648b4137806101360fec71340bb801202ea02fc05f21920f8c72b80c5083e117c72780992c0a3eea039c00900e602ee865804901e63dfa04cc169009101fe0b48fba80e701240b48fbb00123dfc0ca8ed30ad209c4024405f82ea01260048f7f1ffa017c03990c9009200247bf8ffd024e0114077816f1cae03045d990bd088e096c862809b07c6107c1c4909728e2319481940739ffa00247bf805f00e643041f9804900fe05140b7888b03e6146c02480ef001213742b1886f2d162eca039cffd00123dfc039804900fe1644862841b07ba3ff401480091efe049c0228ddd1cae060c0f980e9176642f412d809b0712425c1628099219a08548c0407fa94e05147fe858b2ade4312039c16f00bf06247dd40498012311a021c3ed0bf25bfa014c0c900524312004c0091ffa01fc86593cd031a42f47dd825b023d00a606080bb1cae37447694009801200a403f85a5001200a403f90c9218a432c2c094a6805301a400490c9096e3c9c01480092192377425a90c107e24cdc30040298012432425b8f27027637741728481233e12d430091fd21820e6c19482048013002409d961b1e4e12ecb0e90c0801300a42cf90c50af204ec260851109c6430c1eb804301b2026c065800901aa0a144a4822b2092433434f85e108da4cac1e14043a17a425c27190c300521444260859f218a15e409d8ddd025a3c9c097800900860a12004c0091cad010e10180731bba04b47938033097600248608e570086032c05f90731bb23b4a021c3d700921eb4b48883d082e0e4c43b4029a93e03b427190c3218a0f5c0218049098204ec6ee91a9033247f40748f270066378404d80cb170e4304499884705ce425c014812f00bd010e0988e5701f2061407c8f2701da045c09d80391da642f411683011bc2425c824809b171a04bc122942b008503e66ee812c81db04ec08d82d31f7601fc86580f9163a033c57e8c5b25b220a203fc18b048e425c1798fbb01da165426f85512b2a3c9c09792d321860124ad790c5005201fc0988e568053425c1048213042e083c8249073219a00a4819407f80fe2efc86040ed831603b416a8e57018a04dc86242d5831605d430841378b3201a2076d0c9031603b472b817505c103b612390c901da430c27784db2c3600c484b90c9026e458c16a844f062257a476987b7082e4cfa300d61b0c0247f2076c24701da0bcc3068fba81db091c84b80ed0622458a306d0c90062425c35d87c728110bce0c595b102d21842170c4b71e4d091e0c58ddd048e1b9485e940d28260bccb0887fb0ad60b820c5cffd0c3656c47dd860d212e062caca8ed3217a008449883890135183630686168c371834b0d86108c2f504c85e46119e4e12dc8644311a12e083c18890328c1b18342b494a68c1b137c68746018a5e467a076c13901da37741048217041e412486690330cd219f226dc3e308864312188d0970412085c8248afb21990b5602482d50587113c861422187e60c44161822086234be42c890c507ca0f5c86690c309b657da110cf7f0442052c1f991b485870fccad884df1b7a060426f806c84430fcc11081450a3508861f98dbd1ffa08849778f27038a425c95083110c01088606480bb218a111c76940f382d2065c7dd4029836e03cc0149097233242f2079c6690442377407680ef01e60b0c12982510cb100a618a802100521044a8a46058d3a28fa2feca292b69089611285d120e250a22fcc7350a35086e114820082a3086c0a845ed981a3bfa15cc253283900f69e086730079001e4378a1b06f90016022820f0572001434387cb0fb2001c3e443f5997a4c44663427b8b7e500c2f686730bea121420296cb295651ecbaa9563012e121433984052eaa1a3494b965d14b61c5c13d83f50dce5dc21ecc79b07b117de3df88ad149517b62fb85ed280619e41b59207012e2c822f6c5ed157917de29f8b168beb14dca5345ed892a16fca01874f0a7e2c442f68bdd162e19e400a85f50a6e2be22faca93051a0ce42df85b1100e2c546b386dd0dca181ca7c8e4715be1c74585869503ee205c46396dd022e26fa2f6ca9316220ce424a85bf0b621d3c58a8d670c0e5be4723853714f61c7457c8b0b012e5124884809b07de5772081c569093a53c2026c1030099178e202893c86ab08fc0ae83548bbb0154b5093208baf150ca53876f012e2ae42f185dd098222c42eb85df175204442fa8c19011a17dc2f68c090ace16a22fac8b10bea17de2468ba9063a130460487fb26aa141c9a890b28beb2ea408885ed18125bc42f7c6eb225917b626085070352406c9b18f628baf2ae42ee88b1085e175c2b694a71816141c19784c109fa14e440490b28baf2ae42ee88b11b3a1b7499a84c12622302c2eb861f065e2abc55b808d0aba47ea2f1c75b0bbe178c34c92368bc7151ca5345df8a7a15245fe45dda50e17742a18bf08bbb591c55645db835244649a7858e8b9715cc80b45c785ca) (q (ReplayFast.packedGroup 6 0x18c14f80e90eb2010c03586ef04ae529a035c04309fa034a021c29f01a61d6407480630b561bbc03580df01de04e401580430466129a021c06b01a60a7c3ac80e900c616ac37780df027200ac116812523224fa40a286e902aa010cbaa4155828a57cc71c413981de019c14f8063045a04948c893e90eb203a437781451af217a4baa4125853e1d6407486ef1af238f206fc29f045a0d5c71e80d70305034e031809480d70a7c03593c111660a7c16d822d2d520cd2035c29f05be01ac1ab82390dfa05f2035c29f05be0b6c116806301d201ac8c8964f2d5209fc7108075299a0cd447d831f2cda16b4151406b80c601ac04ac5ad1bda529a035c29f05b601ac3ac80e904b61bbcb0883e080d70a7c16d82df045a01acafc86150dfa061a035c29f05b6018c2d68c5d2c22096c1f0406381a2034c0358063046e0a8c2d4809504660b2a05ec0bd10c5034e068829f01a6122c203822d02460d5ca7984bd1cc9034e06e949d22b60922049c7590882034c484809281a311ec0358b570f3d025623d857680d701ac06880df0efa058404a40df9796034204ac06b0e66025414f868b00961d641ab864d01be53cc51e83f919d25ab41d8817c812b01ac399829f17b205a4084835728fe527406f83530c9a12f4a7981251cca101a035c75901d20a7c374806b0466128c8fb96af012a1ac4295801c81c707645fb40d181d230ec025847b185101ae074804b187659c46144063846e0a7c074806b0096216c398816503d258340528063121e47f4068801d087a15d427b40d1853e03a4035885b00961cc40f481652c1a02949e08063121e05a411086b119d1018eb56822328da4d44031895c814b0a7c07482d917da059a035c47f00d60a7c09c815501c6029416c8bf72d3a08acb9440a5827205540718237053e03441ab806b24de04148c88381128e0a7c07480a5145a099c116858882ab0a7c068835700d61d6429781b70b12073c0aa41b78eb214bc14f835723220bc40b3c1c302ab05740b340e38eb20344355829f06ae46440358237128e0e04937865f020a085410c80e317ed04e63ac80d1053e0d5c035847b146a1e7c23c8061043204e420a81cf03990346074831f04720e04068412580f60fe41f8937d232e0b62068c23f047a4dc40ac802d00d603a418f926f053e059c32e864d046e1d641f580e902aa1bd41d0847f00c20344092958505b105561e484f6824705a40918936827303bc01d812384460b6a06fc29f01be08b471e40d180c20754092892680d70a7c074806b02ca1cd411f823d063e08e4068807100ee048c9b882491b5219eca79805d02b21612091c06b047203a418f838080d703440388079053e03a43ac919106ae01ac09181390702087c39c82f102aa23ec35593af22fd04f668b94a682730a7c03c80710246091403583812321048e14f83572322584409c890e80d70a7c0688077046e1d6430a8bf701c6042434782db027a041413386ab00d610fc27b4105888e111427b40e38c2a464412881b722b24ebc0ec40d1853e09240a182df027a051c0388079043e1ac435b86bd0d52048c1578759067211d423d93a90f3e45643ad89f502fa093411c834f01a2300408285ed17e6038c1c38f56820b17b45f981050fb620141b2424d8eb2464442f8dda849304244874237853e08dc16d814b05be088c1d642478dae147a122c21f1c9108de0a283f708f6147a10cc21d04320b62116c2271419088606f94e0843f0ca4195806081fb3ca415d903481131594502805ba9be159420787570cee542c99d94ab07ce11cc21b8413011203f41d587a7068e016c11b956281d7166c2cc80eb0d8e37045864217993209ec65c42158c8a0cea0f5c1eb1cd243ca109c5a128c5083e2a481bf837e1fb461a420d95e6190a104d2ff175601d469b40a1814247f40c34205828621b20fcc2d705be0a74afc401d8eaa0072028c0510b1634420e8c597187d06fe2b08abe837b12dc43441b18a9227420ccc74d0e4e1dc2013c021004e1ce432a418b831606362af856115a1062e576855d15bd00f6345803c83131e6452841378f324c7a094c281025104c61b78d0d000904be1268280825b002c1bc412588ea41ea049c68d0125047e33b85c6822f332c56c40f98eae0cca04cc4510131010e270804281e71c048e940ed8eaa06c206ac7990a41034632d8486800701d400140cb8e061c32058d3a923aa087c1e780b109ee0c04349845d04c207e439a926100e25622008c35d002102ee1ba81be813f0bbc0e8409981a20962023c047013d01fe050807e81070ee412485a480ff0d4c156934880e71b74185405f8cde21d4a804033889213ca014c5950b3e5c12004c1bd1a69001600290c900920b82002c073000a3ff4014857900123dfc0248f27024a00cc0228bb3031206447dd90bd2196017c12d90c5013601fc04183890f761ef484b884b0fb212ec0a5868721820abc1f982212b8a40cc86682230846334420f8e56810700147fe80091efe017c862819121962ecc1eb82c280ff081c109820d2092425c1a29032800b01cc2bc80091efe01247938125006601140a4859f0b2a4314865971f032e033c7dd90bd0d6a05ac12d82611cae026c82480c5083e12ec103969121820f5c1f290c3219a51cc98b9097000a40ca039c07311023ff2039c0491e4e) (ReplayFast.packedGroup 6 0x2e1404d40a594ce00561408456801b025c00a800d014a0dac55c4015801a1d7c1ad879b014a2c3434080c9002a18fc55280e12372233c8948b4f0a4d0056064879b014a0054652800d0ec202c2064c0a5001a0d6c31b8ae8802b1e6c0528b0d001a00543af835b0d020324073863f154a03ec3918725160e128456d40fba372233c89484b9169e2a3a073c4171242247434085790c6603ec4168897071e0e2c35186a50266097c1f2947c81931e6c0528b0d001a00542df87610ebe0d6c073822f0c42032407dd1132c8646e4a288aa501c2157c57440c99596199c490891d0d0220b444b838f07161a8c352813304be03243f188ab0e46209c57440e78f360294586800d002a2b2c333835b0d02506c3b99417071e225c1ff81a10d461a9457485650bf6117c20985a710ee4b8a00ac0150f360294586800d0ec20d6c3408ae901ce2a9431f822f11561882073c0a5002a2ba4073879b161a07ec006835b0ebe03848dc8d2511a6233c46b85fb0956200489487b32892200c53b40e7802a00343b0879b014a32941688ae881c31c8c3928b0715b64dfca73856301f502c611788aa802b00341ad8636801b02943cd8b0d10ba07ec340857901c2105cb6c951b151e032c371891d124217c42d8800d06ba2ae49a18ae92456157c24a88d311ae0664939887f0f662a9405886a30d4a182430581a307220ad412685c8801b1e6c42e85f10b620384052951b0dc62c34b6c80cb151e1d340068015157202c49a18aa515d2587c393828b26050056368863715b6537c574400d81c202943cd8b0d2db22a3c42e8679002a07ec340942d154a003469286a30e4a225c56d911329be48ac574400d961a17ec2559449050200340fa40e181c20294565853d17fe2ba2070c0a5023a039c1cf80e081cf029456d81210f362c3408e8ab90aca2ba40ab80e68243029408e885d02420ecc20980e0824302943cd8b0d023a2174b9a86810be22b6c1d292290ac214f486988d315d249cc1cf82cf0cd60df4b6a837e81c314f457440b1994a185455c40a582421e6c070885d0e365cd42f881b5156e029453a8b8b11a202c45468ae310820a7c322866110e217ec1a0825104ad02c638d81210f365cd407081b5014a29d45c588d110e6217419096230bf60d049d48934814b2adc42e85f10b621c6c3a6861515460c749fd8b05014a2a3414580b10bf6588c41188ad2226204444988c52626132c0f091d515b102c618e93fb160a02c4468889315e62b9c2ad93a915b102c6145831d27f62c14380871b0e9a20544398657118a4c4c9c284c32289029655b8615154621742f8831d27f62c1434a823904861c0448b871b15c60da4420829f014a192c330814f15b20834058811108c64db446888eb026a069428488150c1e54820dac79b024206d20d9c5f1034f1f9401a412181c221742f881b302421f940d380348367038442e85f101d2546c2e9949911a6067493996e481c30db41ad973506d606cc070832f06fa071453f8a9506421c6c3a6961f051623446dc9396838b0dac0d980e10b9e599453e41b38f3606d455b40e186d60d6c01a80e10ba6234c46788d7100244a43d981b314fe200c53141b38ba62344439871b06421c14b118b510bf609cc8d884af14cd03863b0835b0e36174c468880b10e6038419087052c465bbc2fd91b128920714b718ab481c329fc31b82d1150900d62f881fb0e02181c01a85d32932524428686db11a6233c13b8275064249cc8948a7f11ce171407087f3113a07240d9833c834f174c46b87b311a221cc469888724e61c6c38086630c0e5264a48850d0966588c2e2826d04ee0f8c46f8d45034e1794545412182421b6a052c73510de1c5405240b191261534058820c84b31c043828b8e84af0e0442042518e6e17cc38a82f0849f4edcb0d817e849b0e8c44d4249856246e2035c5f115d20c841ae8ae103520c141d3838d14da2bb4418887325ee2b9401f8a9b1f5e13240354245a4861dd211fc35b10ba08f6573887915d108de11595f8803b33ec6bd8671003908ce6c9879c845b015c55f4221ab5616a207dc6f9054e03ec19840a181420f6a10ccf711fce064484f4215863a1d0a030c3f901ba0182108c117013506d6b9a85cf042a1e7455180e9042208641ad885d2a361db41748ac90c8a06d429e8b0515ce1cdc38a81cb142a088456c4219ae6a173c551879d0422085431b8219288a12e41b696d90c8a322c61781b519221cdc38a84a1142a3154110c31509210866b9a879d042a5114b9a85cf154608540e5879d04221c6c32286790cea2b2456c85f10ac206d43ba8b05296a234210ad7350f3a0844b328a8c83ef0d7c37f87510c5e1ed4ace41e98bae299a0ecd6cf0b4e1ad427541cf82ae0d7c2ae8865117e5674319863122f9073618a835b070a35920b3c36702d2059a0e1c699235d06de7da8f0d1fcd05f67d596bf20bd059e14f8bd882cb3edc76481951ee9055638087210d0504e65868ab70b9e2a8a092c90305dd03beab1824f11220d2a06fc4eb1ef6247a069c56b10a101ce0e582fa80d71cbc3aa8377221207dca24881719ee01ccb4986f705fd010e2b484a123aa0f3c24e8c0308aa13dca4085a68003034c0218c71053e018c3638cfb01d21d6403582db2bee1bbc00084a880d70514af281450a361bbc2d5404381a6))) (q (ReplayFast.packedGroup 6 0x341738ed1065e06a480d879500a200d400896c517f501460d4830520020ddc53a40358f2a2bcc2e54013803a00d43ca83210e0a0034b9985430a6e2b9c564839f17762adc27e8ad90ea20a346e1871f002500d60d48321001a3fcc9ab97332165007601a801d073e381a01bc2e7212100d60d4801d157a0c84006835d060a0e3453d8d6710625ccc43991190d961c742fd96d2803b0c842ac800d0a95004e24985f6802300445578013001a529c57483210ab2152a009c00d294e004c576873306e6525c152836b08a62e9cb06951302ba05645c282811aa60074aa4962b006a07d41894035a272045450c401d910a467c0fe4013865e202400e841900261e0c3c48375240e02c43388b55214e17c41d28ac080270034197880906d61d4cb059513221e1dec3bf80132d4e441414096b3278208e40ae815924de1b94016951b24421034033865f006a2ddc6ab91c5006e0144a3385f115462f545d14035899a0f2c05d401386d6443c3bf877b2a260774b05800d065e06843fd96d1006a5acc9e08239038605740ac80130df20994223844f1b16019c016911d0bba0e8201ac809065e2e1482b401d88320dac8f3885914da2b9c2f88ae902aa2a6a008c06b001b003401a800b0022034c006801d0c8a5c9409c401d801a00d460580d30022575c510801d0136230c045832f098e373c0588117092e2c345b9832f04b22a8c263828b1b961cb200ec01d08f6032200ec01d01a700d4006976d0935007600e80c9802200d400682811162022e09c803506ea04ca00ec035001a0074bb692d0803b00d4006801d0136022c0088035118614f457340a5a15e107c72a408b80220034605803514422c3412c88c3187a30bc5b58b710b6222c4b23822d1545004601a856d002200d400687d50b5216940bb808b25a23824065408b801a00d43ea811301161a7451088c30ea61b743b1878b0f1e194434c812f0162026c08b85b30aba22ea045c035002228840068c0b0ad6034c39884f90dc6467c27a947b0195004601a869d1442003460588c3011a591c2b582810162044c3ea809b0e9e125430f836b0b6632945b988bb1c46208c2918273014a23740088a7281131ccc5de403581e60224064800d006a46f49ba876b0ed2191436e80fb023a03ac288808b1592067404d95dd0241022e075803501c2022c0f941218b2a05442f987472ef903ae0068035237a03ec079811d01d65d0a07cc19d1591035e85a85231f71022e01a80eb01c200342d6808b281e035c674408b801a46f407c895c806b00d400680eb02e216b428080f301c20224045871b2cae23444399119166d022e075800d02e216b406480352e0216ac079808b164e0482045c0e101d600340b885ad0332469c01a80c902e60d2c04593a7161a220c6cf408b8ea619c409a8f5501ae022c347827e833303ac00681710b5a06642d54035801a03ac0b885ab0b5a00d40ccc5691add00d600680eb02e216b44c580a7019200d41ec8286806b05c401a800d01d616b44c5817306d602240648135274e066201ac0c907b20dac1ad80f301c2032401a80f30e36003407581710b5615342d6850106d60d6c0708089277a2344439863722322d820b8c1791c5e05c20cccb0d1032055c55c417182f203ac064800d02e21694b808b27159606841ad80f301c2022454083210abe44520b8c0f301f604862b4811c81f714f404440f381c203cc04440eb8112038407580f384f603ea075c00d011203ac1b5920726ea03cc29e871b01c2032454085f104922b22079c53d159503ae23d80e101920224239853d08be500c0758b0d17ce59945b540eba8060744a488aca819706f43a54089811203240068c0b01960dac903937515d203ac5bc8b8315022ed45be40eb8be22bb419086db15cd032e0448aaf01122ba4044800d181603242f88aed01d64dd41ad80cb0ce2048438d966502e203cc45788ad2252444c6ca85c3031503ce079873f16f617eca6541718112003460580c915da03acb3285050b862dba075caed0be22ba40d380ea826b19c46254133801a0dac89e412188f60224573845f011203242f88aed29222ba207cc1451b4103ae10b8b7d0b1a2c32044c00d011219c407c40838b56169467d8e390292020a073c4211c850226073817101d6158c2cc808881d70034970816d22210226044811d019204cc0068c0b024205b40b4816b2222165459383b5297a342403d95491a7a5b4420f80ea8243022408e80c9001a04840bc81350eca192c2999257164d04d637181350a6505c6073856502e20324099800d18160b3c2d4819900ee01c4289813f0296077c6c88561167a318cb20846a83330034897972282e300342b292e102e2444209ac399164d04ce0068c0b151e003460580c9073e06ccb96800d18162a32073c0e72d9d04863b496bd0ed5039e073800d18160e7c07d814f157a0e940068a931ace2c549e3882524e648f4a5192eb0bf62c4458586710d1207bca2486bf0d825aa415040fb819217c2073c00d18160e7c064875b01ce30445c98c410cf2537c20483f518d62c6438f850514a5039e0068c0b0192039c5b691bd0cf2537c2048a8f16ea2c6438f850502e6236421c8b411735039e1cf800d159e2af433c94df08122c5456f8b190e3e124c0a789792cc503860068c0a8193003498840b18502) (q (ReplayFast.packedGroup 6 0x38eb88834680b303a43d792a51c7e447c48c805915821adca20408981d20b74b288058809301240d6914c80fb0d0c34d81bf1bee2c9a024c17502ee05a4a3180490b4213642ca808d01e201b42cf843b028206846b7851b13da0fec03e8b27157e4aec05b80890aba07aa03ec0e928fe315c14f96290c9a1754071404980da518c2d0859f0b2a05040bb81690a3627b41fd961b087601245938abf159e01f409a856121fe39ac7e38f97220643dc06295df041a12440878ca30f8d01f61af853f155601f456040f182ee05a4a31859502820b5c08580f10a3604541ab86530cba28da16bd4630b420122128c251091d007e0cd801e85ab0d7c55742cb86fa270c1c041178ac2045a162c25915590b0e12c81fc84bb2ac41af810c801b003412e41eb801a07aa15ec00d18710aee00685c0856b00342ef42b3801a3052158c00d0b5d08d60068234854f003441042a3801a0af2150c00d16610a4e00682fc851b00345034285801a2ca2140c00d163509ee0068c1a84e30034ba34267801a4f2a132c00d2cbd097e006948c84b300348bd4257801a4aca128c00d2599093600692b0849300343cf423f801a2ea2119c00d178908be0068bb8845b003459c4217801a2cba108c00d162508360068c4e8413003463b41ff801a30720fec00d17e907ee0068b6283df003464d41ed801a2ff20f4c00d18b107760068c9483a3003465841cd801a330a0e4c00d17b507160068c6e8387003462841bd801a2c5a0dac00d125106ce0068924834f003464f41a3801a0dba0ccc00d174106260068b8082e300345484155801a31320a8c00d186504d600689da826700345664131801a29e2097c00d15b904a60068aba82430034584411f801a2c3a08ec00d181d0466156802c822b00346864113801a08ca086c00d15ed040e0068aea81ff0034a0340fbae6a4a1a07cc91301d219dc08f958503fd03ae242868b026e08a40c440e78e665bc2070d735298902ee0648a9d01762a8c0708aa9012e03aa070c00d01c22a640648a9d01762a8c5528aa70a7e2a6c07391f111a2215c3fa80f3876e143a05dc00d154e14fc54d870901c22a6433280bb01e61c94340971710560d6c1258a9481e70034553853f1536152454b80c9153a2aa404b8e1b09b21a6476740eb801a032454e80e1154e152429f8a971f262a6a073c0e10ac22a62070c00d154e44bc29f8a9a81a7040c8ea83cf0ad22f02064c00d0a8a2a9a05dc69d017600de006803681772a8c00a8a6481170034098406b801a330c2948ab4802700342ac856118c1004600687a10251003600694a70a6e004c0068ae115d2004454296d90a862b02033c727276901461408210807f3594b5381cd0712419200ec381127a0df2009c00d00262d5c1cf8013007e00345438a93225e2a0c2b087250eea235c3d988d50f62234442b81a9081e140c2a180ff0a2a452c2c78a8114fa04341db845f003a14cc41b86f90dd60d6c9e9805080270e7c897803f081e00342b9842f2dbe529c27e84130a621e54a2f8013150632cc54685571f5e2bfc6a2908480271bac37c800d294e517c27e96d909720db492b801308162e64910830301f212241c380e72011004e1b696d90d2e0034009893702d22f6471487151f5e082467e403f80ce0044586803f0f2a10ba01fc011225e0e7c01f406780220034033806b011648ec2b994a706ee36ac0d48aa5029e0e52045c40f225e019c035869b0116004458a408b851a0d740458559067e053c19686790525022e1ae800d0da22b4a035c06700220034a5381a9115229da033c39f00222ae2028c30d061e0dfc130943a803b44bc1cf801d002200fe56d8b1516fe2ae200ec15b02be053c00e912f001a2d5c1cf8e25151e2a0c5498cb311c6239c2aa8491265e06a49de8323064a17ec2a188d111aa07d443987b10fd22a2c2c7819f0bd602fc92340378d3a08ca01ac5fb0bfe135200ec00d294d00460068011294d004e0068cbe802306a4190800d00225ccc01b4011806a004c34e801d055e003408c93571da21e0401f8c851aca1e0c7f78553001a0abc768885d03e600442be84250a2d00fe00693571da21e047eb4037806a004c34e801d055e00dc4188835101621cc3d891190d961b5401f80670d3e163c2a9805080cf003427d8fed245e4172028c5fb0e0a0abc008823f0f8100fe5dd857109a60d848ca8c812bd2467cb088f7c806f004c34e801d055e00fc01b85b903d20dac1cf8539002207b48aa4037807e00d400e805100ce00dc5574067807e007401a8051055e5b1400880378aa600da028cbbb073e2aaa01bc013007e019c2f8860700a21b2c1d188b7006e1ec4b8440518c0e528ca5086ca806f0abc01b839f2d8a014201bc08b155500d60098705055e00d4283871f223622d4939806b006e0d6c42e81fb0be2181c2e282b3073e00443a784970c59022e33c920a806f01ac157801d0026023419081a9006a141c1b5800d006e3fe2035c013064206a401a911b11721ecc01f85070aae1c7c2ed846108be2aac33c920b074620fc2f8806790ba0d6c1c6403f86ba0e3201ac035073e06a41908013003a1c14556828d06ba0c141c68a6b106620c4417887f10e644a4b77833d15ae08bc3198639007e2a641bb922480a314dc00840358a6e2b42009c537001a5ccc00e8013055e) (ReplayFast.packedGroup 6 0x106c71b40c7843e0ca413f83f707e631a463880ae80b7037402d40af81362c9c5b8409f99be111c06340898446187202dc0db019e08c202cc65d2d99012e0278004808703f40024027804e02bc02780430a8a152471f804b15f2016c567404b809e009c02185490e1244bc60b84f100962b2455f87250ac247c42498acb11a2141442b80f3099d012e0278043004e38fc02d84f080871514013912f0086009c0578af9004e02bc0218adf0926013c04b80050e12103c2b2912d2c960ef4b9b85310df21bac55e81a30afe05b49ae85ab0b5202ec23b847d090607c410f830e808722fc8898709004e1d5c8eb91f10a8a010c8978ad7081e1594349805915b211ec0258c7280b322fc88991f1004e44bc02786652e2e1b542b2840f2c9614c498e8aac8097017c6418549157d010e569856f15e1009e027804b04be14fc5768709004e22fc88991d723e22b9456884a1008602ec23d94e915cd009e29f8709004e2abc0258aed04be013c2a48e3f0eba305c56086610c562b9c2428ae92e221c6c8db88d110e601640698ad080b312448e78315064217ec54283670249009e025853f15da097c38485d90176009c45f911323ae47c457284a115a1009e025853f15da1c242ec80bb0d9a2404482825f009e152471f82eb0eba2b0457386330cc218ac242877315d25c44456871b2cca07dc8db8a8505120a6414b88d1119e03a442b91292242053c0a9802703162b443fa888d29b62a843438ae50b6e1f4a013d30701d2034402c8913004e06040c18107014e10741774027835a166c2d08407083a009c04f4059a60e1c6c02c8177080e07540444059829a0384b39805881c3029c0bd841d05520bba068c00501a24f74b8984df04d61bba068c485035a06ac0bc94610895012e12f800b81ce020cb9a804b009e4a1c2b680e10016125409c854f000a15040bc834301a1039eb9a804b0eaa1b5c24a856d25760f7c006854101a32aac55f81cf1595012e02580af8a8a1234a53404b84be012cb9a800a809702ec0258a8515d202bc57097350106022a057c317009e2302025c0bb00962abc2e78ae88097013c1b380052e6a2b84089804b0545013e05780f70106039c29f80af06b603dc5e98ae90dfe013c08980d102224e3c0b380bb15da317c56885690b4e140410a868500862b92088c0e70a7e2f4c1ad80af009e044c0688aed15d21bfc14f80e90c2a29b459288d110a621cc0888c570cba0c7c568854902022b041d18ca88223039c057853f15da2ba41ad861514da2c9446888730e361bfc09b81110e8104de07380af0a7e2f4c0278113062a2edc2a4816f27ce2b02088c0e70a7e2ba40578aed17a617ec0ac815d03ea2b949fd85f105de5bf2027c0e70a7e2ba40578aed0e361bfc5e9829f01ee0d6c09b806300a204440d68615009e29b462b8b2502d2048c468890f04fe21cc18a888f0d8d04de07380af0a7e2bb45748bd3053e0d6c57380b1053618542fd823d267a05740ac82ef0361044602880f982ce4e3a07bc0e704bd013e031804e81d715d422c40e7815e0d6c12540738eae244c03940af815e4f941af835b157a039c55b8545156203ac8978aad23e223442a48857155603dc05d9377280903de9b980f90be214d455c40e786be039c556912f01d714fc16a40e78e1202bc1af8abd27ca0d6c29f8aaf0a8a2ac42a48ab9155622941d191f118be234405d885310e60a7408040af86be082408580f706be2adc34580e7155603ac09b93e9015d039e1af80f7156e175c07382b481ef0d7c9f2835b041a1a642a28ab102165cd41e68377155a03dc9b980bb02223e5c2b3853f155d083634e835f14ce0054b9a82098a8a2ac20f1c17502f2382a05fc0bf033d039e08580e706f104b608597350259076623d8042820314142da8493020212fa0e2c00d02260f1a0cdc56508f61a344a281d91af202d209ad7350a9d032637c82ad121a00b2046c37325fe01c450c4083aef60036398873301925cd409a878706ea00342d493630b5600a626b8a00801b0034064847b019206b4006813506ea1e1c3c297350e5e1cc42d2808300824ba4014404f9af60a0c3274041ae6a11ec68e85a4801b04d41ba80410d6a1ccc39893e10f0e0324b9a85cd02ce0cbc027800d216a066c766404f865e00347bc40418192173409a87330e624f841ba878701925cd402081e3011a0714058855d1f8e013c0ca8ee5088a16920f1caa3022207167cb855d016104d608580c8821f059c9c440c9a94e032408785030081043e0208557021e44043c390de821f1dec3be90da81931cc427e405186ce0002020c0c900821cc456940418e622b6c398973500a20dd4399872f00822a6456b8ad9063a180c85085bb21c50106398973500a20dd496d85670e6604bc54c8ad1063a15048508abf00820cba028c6ed0e321cc439787332e6a042c3c3812f15322b5c535805103c611ec2d581a109d22a0c1b38bd900921692085d73516050326398812f01921cc40858b9d0e6611ac36e810f252220c441787af0eba38fc3308adb16ca2a0a087c3631505032639980c882171ccc39787311532483c1b38c45035215e40878209038a085c18e81e302161fec9aa9351054e4102087d20f0a8e2afc025805182260142085cfd30efa3f52069c6730ad2178c4fc404381a6010a078c5010e85)))) (q (q (ReplayFast.packedGroup 6 0xf1422a827d016908deab1881e846b043c2f140af8a5a02ea011c023015d03ce07980ae802b1a7400a40118d3a00420ecc1d9015d016e02d80ae805f00bc057407380e602ba020c041015d08c616580ae80a3014405740d781ae02ba115c69d04a102c634e80b080c7018c0574227848e02ba049c093015d00f601e80ae80bf017c057421b9cc202ba06ac0d5015d038607080ae842f293c057421598fa02ba106ce63015d082e71c80ae8413107405741f9928a02ba0fbd755015d07ae6e680ae83af203c05740c1818202ba0eaca35015d031e06380ae83a731c405741cf930202ba0e2c94d015d070e65680ae837f2d2405741b18a1e02ba0d6c3c1015d066e64180ae83332c8c0574197acba02ba0cac281015d062e98f80ae82f75cb40574179873a02ba0bbd501015d05be1c180ae82cf1b5c0574155ad6a02ba0a9d5cd015d05469f380ae829b4c1c057414998e602ba0a1c891015d02ce05980ae82734a0c0574137a55202ba096d2ab015d049e8fb80ae824b1adc05741238d6602ba08fc6b1015d046635680ae822f1aa405741138d1a02ba088c68b015d043e33980ae820f19bc05740fd8d7a02ba07dc47f015d03e623c80ae81ef11d405740f588f602ba077c6c5015d039e36180ae81c71b1c05740d783365b3c0478c7280ab592c045402381c60cbc07380ef08f642bc9f180f30af21a7423288490f8a1f7472a847b0d1a0d2c7668023035a06ac0b5817500aa186406b8fb91e3613347338195163d008e23d802281c70cbcb96880901de038c079c3c1011503be23d90af082e029420d90a706960154011c02301e5015623d81ab035a1a3422580ef00aa3982079c5ad26c62cd2077c68d0896086c02a837a81130aac08c4019889e006200ac015022602240e28083054103ae29d927128bd00560898015015d039e0278264802b090c00a40e397860542070c68d18d9030620280c081bf1a5c07540dd810604b206dc16d0245034e9c682bc81935cd4a6040c78de60902060c67314b502f633b81d301c502de23993892716544c0ae834718e902be013811e813b5adc2d3400180020012044c00d23a1020634b80de80e712142d6968105210196a2f94a680871c6c3928ada8077066411a81fa805f01944e1402388f615a42d54001811237c41ad8043004640141c290a1005e05bc0008073224a03d401d95e101de31e2039c2271be2056c0398c7901de220a017c02306b600bc0c3407380e64bea017c023200a396c06083852142010c07482af0112041c1669035015e0f4c04e815f01020ae4a0e904f005e25040938f86813b010c0838089013a50749e8968a813b010c0119005070a428472d82cd206a041c06082af01033b64040809d0f8e1fbc9f9904f05ee31e2057c143044e40146f88ab31db2064c5f590e08047008c1ad8089008605a46728f2902d6396c06d804f016e042c20380af017a107c21090d907e2435205ec1c302a2157c25b843321c102be63480ae816f008c0b480011e5205ac72d808901b6010c1ad915b1bc25bb485089031f0e105c511968b0fb20c1c76c4023804602240b48f2901b60b3c5fc80ae804705a4794804306b600ac0118411000602be25b90de808702bc0b48042815f40141c290a1040a010e08a80019e5202241ad80010086428415b804f02e1010e1ad80890002544c027822703ae010c0b8400184da243cb27921d29da0002044c0af1cb602241ad8ceb200a051c02780b7035a02f487080c7021611dc23d8949037a0944629855f05a2040a063c08906b633ac80280af1cb602dc0d680bd0187000c2d240bd8af2026c061800321be051c2cc90d9083e1f741f187cd109e11bc52f84b50776435205bc09b015e396c044835b19d6401400190df22b6385c06790d91db202f43e187cd0f9e213c1f1809b0186507c139841f08d102be044835b19d6401400190df02ea12dc7944089893e428203ec06f005901d613096b0809331e4ad8820a80330aac0644003a6ae1684001822302920cdc1638089035a00640248005080e0fcc28885e926a216542cf807500fa05ac24c80af1dea34ac0cb82fb1de102be25d8dff1f820bec0cb8b1e80fb31c41f98c69164e02bc03e8d8d009e055203ec63d037d01d611181ad016e0a1a024d3570006088c20383f3029206b419b82c7011200649a885950b42167c25293350e6653b4615878b0c8a5a7c9be8023015202ba001d3570b42167c0018511009203640d68407043e08ac363807d01165bd41528359047201d203ec08b2dea0dc403ac2510a7e02c2024d3570a2203642d0859f225e08dc19780d3009203ec07c837c8093042c0878a5f057614fc2de400381ce01d4176814900060dc40248d6f066d01269ab81ad0b4222840634003a6ae06b4024807505da037417a85950b42167c1bf808b2c82228410f82cf07e6000c03e40dda6ae1684b7584a5011622840d680c680eb4d5c2ca85a10b3e01d406d8291044e0a1ca1f8c6c80fb01f424c4075a6ae042c07385950b42167c03a822b06521b1c04d808b054a0d6411c80dd21c101d69ab85a100ea31c42034075a6ae042c073804902920cdc0fc85950b42167c0d080f300ea0fec1f9817918d2031cb209449059e01f407040f3880e4d5a073c1491ad103866c681ea81bb045c2bf40d3846e1b1a068c4350842) (q (ReplayFast.packedGroup 6 0x81c0188278804702ac1978009173e025c2af8bd30205006608a93e30012185419780af001a005c0ae86f9069a02240118219022a4f8c30a832f001a08e400c8029007e048c04c4029888e07cc2d64023806e428200cd5a10696113c213890c802f185499e96b10302060c8fe834b1ac6021c00c80cc801b045430a832f015e00340048017267a01d4b5882ad269202aca3f8255004600a49f181750696358c0dd902d1ef23c6c4fe90468053045430a8009267a0ab428e4023855a00dc2cd85a10b4600bc9f6834b00c605f47db90ad21623dd48218e5102560f8c0234017801a045430a80af065e05740ac816b02d21a6c00b80370b3616842d180551efa008c03d800e804706ac067840707d2080411e81cf27d2544a00bc00d022a1854004832f02d202bc0b58ce1007204540ac815d035602ac2bc80cf00463de478d80451bce005c03d82030052527c082859908e6018c85a40299caa029485784bb018a429cb4883e507ae42dc8548a8913ae0e5c03e40179caa06ac2bc840707fa028c1e980a5215e333404d846724aa352a006c1150c2a02bc197800904ce0924aec90b30af6020a004c009022a0054006816b008200cc0a896ec801b002408a8015008200cc9c896b3065e02bc0068029002e01a407693e10dca0d5c32e80de802f013c13381030aa6005a014d563019e06bc0a08184802f32341498164801b0d5403f974d03b5002608a80150082099c00493912d660cbc057800d23fa0602006c041190e03340db9563088e0a4c0f98a9e8013045400a80410066002401e96ec80130454025800d002a04443c6815d0082099c41c8009065e02bc28c84b1005201340684009907205740ac9513005a003400a81110f261e34152960d226a002403888850626503c00b407182b2057400a8111276e0234b0d80710856061c07b80a8802f005c0fa4009888600241e5939903d50346a0e8582809b02d441c914c809704541b980af065e0dd41a7815902ba0054020826702224f8c06882930096061cab1842d0099012e8fe968900963d9a068c0d1030e0284b448ded17562cd2068c42d2eb5032608784368187461c93683e307ba439205cc22505b902c612b81a681570d6c1258114812f009c0de4079a016063c76d400b958a336c0c880d0800b002c89686eb0df21b8c2b284132d9e057c0ad840f249e592c03c8757006e025c612816902da001408a8bd918420392005d12d0dd65dec37c86e3081e493c1de964b00f25b3c2b28757006e0dfc1be81f1012e0c3cb95800b0185025e4f0822080f344bc0bd81492d9e025c03892ff077a2bbc091811900f200ac0d8803307a251249ac9484812f05ecb678149036203d40a7840f0aca592c1de924f01ae27b40eb85a72bd205a40d0816d0156025c05882c5169502c60218561033e10a43ba40938abe1584119912f045d0206040973501ba22c405d407780ee097a041c587216a111c8574081a94e15140404017824a08e4399816307de02e40e3801711f9020605d85f50e66040c1e38077849200dc01940418106010202ccabf0a9214f40f440418ada01dc0b3973502164cd402c837904aa010203bc0d5035601dc2b6973501ea169203bd73502ce527caf980e28067044401985ef019100ce2b98dab006648ea00fc01f1a8d00ce040803302d205840af82cf02da01dc0dc81c101620b7c1734077806602040b0815f01b201dc13781f880ef00cc0b5808102c2057c06c821502da05a4209807702221d542088093022a104c08383b31695036616781110eaa385c0588093023e10ba058c65d2bde307a049c40f0cbd00ce0408be3294e01dc3aa8d170816047c019945f0a7502065f194a700ee0b4c9db851900e23ebc02c830125fe102c0928db5010101de207851709f901967aa817e80b31ccc0934055880a085a025c40b1a2e00cc220864d023e00542058d170da60752014c11f0125007e00f8e8303263d5a005c04b028e00a402c8e1708ee11cc1fe80d900160ca404d805501160dc464980b10a8208aa005c04b1c2e0164005964b085e0df2005c04b028e385c1fe847708e600a402c832f01b2026c00580db0dda48c4611400b898a0744005819d0a7a0aca025c02900960194302956f0096529c02c8d1680cb012ca53805908e24be468b404b805201642d4814b0862026c2399723225e019403b832f0592012c0ce80eb8a7a040a03bc05908fa11dc10f82051401019601480590b52052cb9183fd044611f409a806505ea0f8459e8a01088a023cb2084fe80cb0cbc500837d06921de2031c20f056100a607a8e1700b2280407a80fb01f200a470b821f00b2018c1be928709ca04f2014c32f01ea016470b802906e2022a02cc037022e047c07c80f501f609243aa8059043e541c70b8033034604546f74059806e03d4124877d0eaa047c08b832f00b24d44afc80e901ea00cc160853b00c625ec938806480c70d240314059865e00dc02c836700c5016610e8077006e03d4124877d0eaa03e408f80fd022e03ac1bc803300b2089c11d40eb806e03d4124811f0eaa03ac22089e68103104c04040eb806e045c07a82490efa0cbc074811f09ca1d5470b82c112f603aca5341d1801a005409341a783a2154c0d342478612094c63c40bd817a309c1a3408582c21d5c042814284831bbc2bb423d805a) (ReplayFast.packedGroup 6 0x21cc14583192b4a17ec28282852cd20554035402180160724b32823e8037157c0054019802602bc005801b0abe024c0168189002e00648ee828b11ae26dc3d996a4803700840058035002602bc012803d11a2202c40a8873007207bc0c48233002e006c116871b0e0a19b488c828b26260afc2fd81e1095a5c9c39581dc807314f40144035804204c400882348043004c0b882110016004c19780af048600846dc8705020602ec2af8057213e15a40974013804e004c08140198022002c34281d903b9004e01380410032004407a810f295600fc2f183a3006a004c008814d014e043cb88800b043e00e41ad8637025100d6008810f0bc6066c2b4849500260a74005855f00861dd4468887310a6233c01a863702ae4e8c1ad80ff05861b3c080403583fe07f408e8035239d010600880f50226009c00c810f2e2252ac01f8041018e0114a3d8236808b0044053810f01d20ea4022845b0412274c1958012808b004437e942901cd0106008803f014e043c07a971101d21d641b38041028631d40a680392b0a087cafc80b280830d9c14f835302b202dc00c403d8016224c01e403f8022054201ec00b24321dd49ad93bd039a1c94146403b8022043cb3b816b063500e648180bc806f157c00281ec8017002c04b4033801602c2018c00b048100be005803a800f002c003402d80160ac2015c00b16550096005824c8043002c1c0401f80160df200ec00b06fd003e0058576800305b4000400b80220104019825e800713f4001801d2e6a00440058029080a08c400781c2801713f400e8011022616742c9801f1af2105c6fb800b0696362404e82c08017002c09f824e803b000c6b784fd002203d400e811307f60fb40e9820b1a35007628d814509fa00440208003003a1014118802b0385007628d813f028a13f400880f50226007c00180050052008400e834b19a6106c03c8f8c803b13f400880410006003cb809695020e0072010c17f0046061c1a48024803f35e46b784fd2b86084c2ca840700220382001cd791ade13f400880f50006084c2ca80e1080d000e27e801101ea35e46b780030042007c2c98049005a1134227808f25fe00bc01480a90ece4362017c01101ea044c002818b018203240d6819701e6070c12386f302e6348c17c85d117ed007e0108c250042007c6bc84fd002203d4089810b000a00bc6fb840525be09ec0cd91f5031a37a402f402f803e07940478011038600a4054800a804335e409f95ab0236586c28d802107e600440e18052804710ec011402d83ca164c6d740259ade13f41f9806d2e0221dc203820d004a348c032400f87e6146c09f84fd1ade101c036801101ea35e408980030056003c6be970110ee57a42c9820d004a07dc05a93e9048d00ae00880f5000600ac2c981bf033647d40bb81532d5100ae0088197017203ca001c3150296004400184fd2e6a146c00283f3038600a406980590a9214f424881ee800700440a580032bee13f46bc95c713da146c071820b07e601cc0148b27069650ec33d4023964e00a200dc23304e2019c0c4401583f618dc0c44011802a1a040088027003602ec0118211063a00b40b8966702061c0c078802a805b0c74b0f88d110e620542f393130e0a5694016812e8057009c1088015003602ecb0f88d110ae00ac901812e805b0784b7785fb2e4e0482015c027042200dc01596f28047009c011401b804e004400d95d50045006e0138011002a05c401b821104560c84382892d0e8a180c0904011804e006c0028011002700b40184011802a1dbc369808b055e006c17181cb0026004401781a9021900be340877711ae1ecc4688857071e0e3413b8275036a06cc086812f0e4a140c249914b09a2184c1eb87bd0d3e2074147832680230054340876f0da6022c00d81cb00261ddc468887310ae0044018825d04b21c948a583b7221204842f58210803700540188681004e06d40d981030a7a18dc2af8157092a48ac9d085370a4a100446988cf11aa18c4201887f0e161fa436a829705321eac3e8884b003609dc1398387015a067a00dc01b04d21a840d280be802b00bc04b80150063009c094402f812e02041718027005b02ec2e78210805715a429e90bf0053009c0994023806e08aa00cc53d0265005e0278102801b0b9c85a4009801a558c00c8023006e054497f940f1756507408a8009002e1d2450e804f0061008e006801925fe503ca0e81150012005c6744019801a558c08a80090306005e35a974d01220a52006c009022a185419780af001a005c13382491089005e9f181150012185419780af001a005c00c958b0a32028431d834a803304549f180090c2a0cbc057800d002e08e400c835104b6008c2238243022a1854006823900320d4413093e300120cbc057801704b600bc01e8023013e00a403782630072164c015802c807b050c1a5402b822a08e400c835104c24f8c0048615065e02bc006801704b600bc014806f0056098c01e8107077d00f601c8593146215e40ef94bf00f6080c0ca83af089e0d2c67a809f0e7a030c67c403981de038c08394be805f045430a832f001a00dc6744029822a08e400c835127c6002430a832f015e003400b825b04c20564121802f0696008c2238029013e164c016804f19f22874018c41f026500b65188fd11fae34c471d8feb1fda))) (q (ReplayFast.packedGroup 4 0x14f4014810f025a10140d48d7500564012003c0110026001c000805101d2529c0f782b303520a746ba80310a16406a003c00100160f54a5340018022000400981972dd900060098033002a001c870800f002200046f084ef19e2086a000c1a10002529c32c95d9192d001e003813b0031001e00881af245a016c06781370436003c32484ed09ce001a00cc109028e2edc00f801d053a078c16e96dd00ba008a00ac0110ff6004c01981a101ee527c03081e700d204245db8015003e0b749f580ca802b000487084470cb1004e00894a7002602142a180288027004c4d28028800300048024013802210240878757294e044c09680f7225e000c0cc802b00762032004c00901d600a2004c2110206004c0b8801100161c6cb2b88d70f662344439855f0032005411a8013064219b488c85fb0a0200841ad8009004a006c1c840258bf6068401f80a70022043c089863b2956071440f8b2d0bf90086008800b0e3619b42fd8321048a006e13681c4802b00440058013002a07b40fd81ff0e360c8400d80372cae0914468826d10e619b42fd853d038a00a200dc0130229005600981150016004c00a800b2cca0d74005863703dd0066005801300320acc017801b0042224c4679129004a52dc0ff40258022002c01780211126234440a931303c2) (q (ReplayFast.packedGroup 2 0x4087812d0272000c114856902f1000e0088001007e029c20280f5022605bc00181ab0129000603b8027000e153400080130016529c006818903de06a419080172229003600094a7001a14e4014400d802203ca003d4a70a6e004c01980010016529c0c481ef07aa0c8400640018022000402894a7000e) (ReplayFast.packedGroup 0 0x400280270002002407580290022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38248 : (runProg 6 (evenMask 217) (s38248,get4 s38248 0) p38248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h42 h46 h64 h78 h86 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38248 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R Z7456 u31 31),(R u1 Z6 1)⟩,⟨Z969,Z4622,Z969,Z969⟩,⟨(R u53 Z1888 53),Z5566,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2669,Z6630,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z176 1),Z3780,(R Z7672 u64 64),(R u1 Z176 1)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5076 u22 22) u86 86),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2067,Z5819,Z2067,Z2067⟩,⟨(R u53 Z2808 53),Z6907,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,(R (R Z4157 u22 22) u86 86),(R Z7847 u64 64),Z440⟩,⟨Z1384,(R (R Z5181 u22 22) u86 86),Z1384,Z1384⟩,⟨Z2242,Z6090,Z2242,Z2242⟩,⟨(R u57 Z2948 57),Z7079,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4312,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5395,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2459,Z6382,Z2459,Z2459⟩,⟨Z3246,(R Z7257 u31 31),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,Z7501,(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z4660,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u46 Z1942 46),Z5672,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2714 u124 124),(R Z6705 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3833,(R (R Z7704 u31 31) u64 64),(R (R Z253 u14 14) u22 22)⟩,⟨(R u121 Z1270 121),(R (R Z5097 u22 22) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z5838,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2880 u64 64),(R Z6931 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z545 u79 79),(R (R (R Z4179 u22 22) u86 86) u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1407 32),Z5215,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2295,Z6146,Z2295,Z2295⟩,⟨(R u57 Z3003 57),Z7131,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z758,Z4374,Z758,Z758⟩,⟨Z1706,Z5417,Z1706,Z1706⟩,⟨Z2499,(R Z6457 u31 31),Z2499,Z2499⟩,⟨(R Z3314 u96 96),Z7299,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z7583,Z88⟩,⟨(R Z1070 u86 86),Z4696,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u103 Z2007 103),Z5697,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2735 53),Z6787,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3874,(R Z7747 u64 64),(R u4 Z345 4)⟩,⟨Z1313,(R (R Z5130 u22 22) u86 86),Z1313,Z1313⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨Z2907,Z6979,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z583 68),Z4226,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1471 u31 31),Z5299,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u46 Z2356 46),Z6222,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3074 u64 64),Z7178,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4420,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,Z5484,Z1789,Z1789⟩,⟨Z2576,Z6510,Z2576,Z2576⟩,⟨Z3359,(R Z7376 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,Z7641,(R u68 Z160 68)⟩,⟨Z1172,Z4732,Z1172,Z1172⟩,⟨Z2044,Z5800,Z2044,Z2044⟩,⟨Z2753,Z6861,Z2753,Z2753⟩⟩,⟨⟨Z387,(R (R Z4124 u22 22) u86 86),(R (R Z7795 u31 31) u64 64),Z387⟩,⟨Z1340,(R (R Z5165 u22 22) u86 86),Z1340,Z1340⟩,⟨Z2223,Z6006,Z2223,Z2223⟩,⟨(R u121 Z2932 121),Z7028,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4278,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1507,Z5336,Z1507,Z1507⟩,⟨(R u15 Z2420 15),Z6306,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3199,Z7199,Z3199,Z3199⟩⟩,⟨⟨Z917,Z4510,Z917,Z917⟩,⟨(R u4 Z1834 4),Z5524,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,(R Z6578 u31 31),Z2623,Z2623⟩,⟨Z3424,Z7431,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3564,Z7463,(R u1 Z14 1)⟩,⟨(R u4 Z978 4),Z4632,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z5570,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2678,Z6646,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z206 65),Z3791,(R Z7686 u64 64),(R u65 Z206 65)⟩,⟨Z1235,(R (R Z5082 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2072,Z5823,Z2072,Z2072⟩,⟨(R u117 Z2833 117),Z6911,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4162 u22 22) u86 86),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1388,(R (R Z5185 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2250,Z6102,Z2250,Z2250⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7107,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4324,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 Z1623 32),Z5401,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u46 Z2467 46),Z6406,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3257,Z7266,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,Z7516,(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z4670,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1962,Z5680,Z1962,Z1962⟩,⟨(R Z2718 u124 124),Z6719,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z277 u86 86),Z3841,(R Z7717 u64 64),(R Z277 u86 86)⟩,⟨(R u121 Z1277 121),(R (R Z5101 u22 22) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z5847 u124 124),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z2893,(R Z6937 u31 31),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4183 u22 22) u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1422,Z5256,Z1422,Z1422⟩,⟨Z2336,(R Z6166 u64 64),Z2336,Z2336⟩,⟨(R u57 Z3013 57),(R (R Z7144 u31 31) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4390,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1744,Z5429,Z1744,Z1744⟩,⟨(R Z2503 u110 110),Z6476,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3319,(R Z7306 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3690,(R Z7596 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1153 u31 31),Z4704,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u103 Z2013 103),Z5701,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2739 117),Z6823,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3879,(R Z7762 u64 64),(R u4 Z352 4)⟩,⟨Z1326,(R (R Z5134 u22 22) u86 86),Z1326,Z1326⟩,⟨Z2198,Z5954,Z2198,Z2198⟩,⟨Z2911,Z6989,Z2911,Z2911⟩⟩,⟨⟨(R u68 Z590 68),Z4236,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,Z5305,Z1476,Z1476⟩,⟨(R u46 (R u42 Z2365 42) 46),Z6234,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨(R Z3078 u64 64),Z7182,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4484,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u103 Z1802 103),Z5488,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2585,Z6526,Z2585,Z2585⟩,⟨Z3376,(R Z7397 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,Z7645,(R u68 Z164 68)⟩,⟨Z1179,(R (R Z5061 u22 22) u86 86),Z1179,Z1179⟩,⟨(R Z2053 u39 39),Z5805,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2758 53),(R Z6877 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4128 u22 22) u86 86),Z7805,(R u1 Z401 1)⟩,⟨(R Z1364 u31 31),(R (R (R Z5169 u22 22) u86 86) u124 124),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2228,Z6030,Z2228,Z2228⟩,⟨(R u121 Z2936 121),Z7037,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4286,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1533,Z5357,Z1533,Z1533⟩,⟨(R u103 Z2432 103),Z6322,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3207 u110 110),Z7228,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z941,Z4596,Z941,Z941⟩,⟨(R u68 Z1848 68),(R Z5529 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2647,(R Z6592 u31 31),Z2647,Z2647⟩,⟨Z3465,Z7436,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7476,(R u1 Z18 1)⟩,⟨(R u4 Z986 4),Z4642,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5576,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2689,Z6662,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z213 65),Z3806,Z7692,(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),(R (R Z5086 u22 22) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R u117 Z2843 117),Z6917,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4168 u22 22) u86 86),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1392,(R (R Z5189 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2273,Z6118,Z2273,Z2273⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7119 u31 31),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4346,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5405 u124 124),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2485,Z6422,Z2485,Z2485⟩,⟨Z3261,(R Z7282 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3616,Z7528,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),Z4678,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1971 u110 110),(R Z5684 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2724 53),Z6740,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3860,Z7724,(R u103 Z317 103)⟩,⟨Z1290,(R (R Z5108 u22 22) u86 86),Z1290,Z1290⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5852,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z2899,Z6941,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z561 4),Z4190,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5285,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2345 u110 110),Z6186,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 Z3037 121),Z7164,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4400,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5451 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6490 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3337,Z7340,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3708,Z7609,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1160,(R Z4712 u124 124),Z1160,Z1160⟩,⟨(R u103 Z2023 103),Z5707,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2744 117),Z6836,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3883,(R Z7771 u31 31),(R u68 Z366 68)⟩,⟨Z1330,(R (R Z5157 u22 22) u86 86),Z1330,Z1330⟩,⟨Z2212,Z5970,Z2212,Z2212⟩,⟨(R u57 Z2920 57),Z6998,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4248,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1495,Z5318,Z1495,Z1495⟩,⟨Z2404,Z6262,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7190,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z894,Z4497,Z894,Z894⟩,⟨Z1815,Z5494,Z1815,Z1815⟩,⟨Z2602,(R Z6534 u31 31),Z2602,Z2602⟩,⟨Z3385,Z7412,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3749,Z7650,(R u68 Z168 68)⟩,⟨(R u32 Z1190 32),(R (R Z5067 u22 22) u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u103 Z2057 103),(R Z5811 u124 124),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2781 117),Z6885,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4134 u22 22) u86 86),(R Z7811 u64 64),(R u65 Z421 65)⟩,⟨Z1372,(R (R Z5173 u22 22) u86 86),Z1372,Z1372⟩,⟨Z2234,Z6050,Z2234,Z2234⟩,⟨(R u121 Z2940 121),(R Z7052 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4296,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1590,Z5383,Z1590,Z1590⟩,⟨Z2439,Z6342,Z2439,Z2439⟩,⟨(R Z3232 u64 64),(R Z7239 u31 31),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z954,Z4604,Z954,Z954⟩,⟨(R u68 Z1857 68),Z5552,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2660,(R (R Z6600 u31 31) u64 64),Z2660,Z2660⟩,⟨Z3493,Z7442,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,Z7481,(R u65 Z24 65)⟩,⟨(R u68 Z999 68),Z4650,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u46 Z1926 46),Z5582,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2699,Z6682,Z2699,Z2699⟩⟩,⟨⟨Z225,Z3827,(R Z7697 u31 31),Z225⟩,⟨(R u57 Z1254 57),(R (R Z5093 u22 22) u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2100 57),Z5834,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2847 117),Z6924,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4174 u22 22) u86 86),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1398,Z5193,Z1398,Z1398⟩,⟨(R (R Z2291 u106 106) u124 124),Z6130,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z2999,Z7126,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z720 15),Z4362,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1692 65),(R Z5412 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,(R Z6446 u64 64),Z2489,Z2489⟩,⟨Z3298,(R Z7292 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3620,Z7567,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4684 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1975 u110 110),Z5691,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2729 53),Z6781,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3864,(R Z7736 u31 31),(R u4 Z335 4)⟩,⟨Z1302,(R (R (R Z5112 u22 22) u86 86) u124 124),Z1302,Z1302⟩,⟨(R u42 Z2151 42),Z5859,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2903,(R Z6970 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z574 68),Z4200,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,Z5290,Z1447,Z1447⟩,⟨(R u46 Z2350 46),Z6206,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z3041 121),(R Z7172 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4412 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z5479,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6497 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3352,(R Z7352 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3722,Z7635,(R u4 Z155 4)⟩,⟨Z1165,(R Z4724 u124 124),Z1165,Z1165⟩,⟨(R u103 Z2027 103),Z5794,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2749 117),(R Z6848 u31 31),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3903 u22 22) u86 86),(R (R Z7786 u31 31) u64 64),(R u68 Z373 68)⟩,⟨Z1336,(R (R Z5161 u22 22) u86 86),Z1336,Z1336⟩,⟨Z2219,Z5986,Z2219,Z2219⟩,⟨(R u57 Z2928 57),(R (R Z7008 u31 31) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4258,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1499,Z5325,Z1499,Z1499⟩,⟨(R u15 Z2411 15),(R Z6292 u64 64),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7194,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4504 u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1827 4),Z5504,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2609,Z6562,Z2609,Z2609⟩,⟨Z3417,Z7424,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3763,(R Z7657 u31 31),(R u68 Z172 68)⟩,⟨(R Z1205 u22 22),(R (R Z5071 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u103 Z2062 103),(R Z5815 u124 124),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2787 117),Z6901,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4143 u22 22) u86 86),Z7834,(R u65 Z428 65)⟩,⟨Z1376,(R (R Z5177 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2238,Z6070,Z2238,Z2238⟩,⟨(R u121 Z2944 121),Z7070,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4303 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5391,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2454,Z6358,Z2454,Z2454⟩,⟨(R Z3237 u31 31),(R Z7247 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z964,Z4614,Z964,Z964⟩,⟨(R u68 Z1863 68),Z5559,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2665,Z6618,Z2665,Z2665⟩,⟨Z3500,Z7448,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R Z7458 u31 31),(R u1 Z9 1)⟩,⟨Z970,Z4624,Z970,Z970⟩,⟨(R u53 Z1891 53),Z5567,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2671,Z6634,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z180 1),Z3784,(R Z7677 u64 64),(R u1 Z180 1)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5079 u22 22) u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2068,(R Z5820 u124 124),Z2068,Z2068⟩,⟨(R u53 Z2810 53),(R Z6908 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4158 u22 22) u86 86),(R Z7852 u64 64),(R u42 Z456 42)⟩,⟨Z1385,(R (R Z5182 u22 22) u86 86),Z1385,Z1385⟩,⟨(R u42 Z2243 42),Z6094,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7081 u64 64),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4314,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1617 32),Z5396,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2461,Z6384,Z2461,Z2461⟩,⟨Z3247,(R Z7259 u31 31),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,Z7502,(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R Z4662 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1951,Z5675,Z1951,Z1951⟩,⟨Z2715,(R Z6709 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3835,Z7707,(R (R Z254 u14 14) u22 22)⟩,⟨(R u121 Z1271 121),(R (R Z5098 u22 22) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z5839,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2881 u64 64),Z6934,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z546,(R (R (R Z4180 u22 22) u86 86) u124 124),Z546,Z546⟩,⟨(R u32 Z1412 32),Z5220,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u46 Z2299 46),Z6150,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z3010 57),Z7132,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4376,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1712,Z5423,Z1712,Z1712⟩,⟨Z2500,Z6462,Z2500,Z2500⟩,⟨(R (R Z3315 u96 96) u124 124),Z7300,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3647,Z7585,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R Z4700 u124 124),Z1129,Z1129⟩,⟨(R u103 Z2008 103),Z5698,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2736 53),Z6788,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3875,(R Z7753 u64 64),(R u4 Z346 4)⟩,⟨Z1316,(R (R Z5131 u22 22) u86 86),Z1316,Z1316⟩,⟨Z2193,(R Z5866 u124 124),Z2193,Z2193⟩,⟨Z2908,(R Z6981 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z586 68),Z4228,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1472,(R Z5300 u124 124),Z1472,Z1472⟩,⟨(R u46 (R u42 Z2359 42) 46),Z6226,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨(R Z3075 u64 64),(R Z7179 u31 31),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z859,Z4478,Z859,Z859⟩,⟨(R Z1790 u39 39),(R Z5485 u124 124),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2581,Z6513,Z2581,Z2581⟩,⟨Z3372,(R Z7387 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,(R Z7642 u64 64),(R u68 Z161 68)⟩,⟨Z1175,(R (R Z5057 u22 22) u86 86),Z1175,Z1175⟩,⟨Z2050,Z5801,Z2050,Z2050⟩,⟨(R u53 Z2754 53),(R Z6862 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4125 u22 22) u86 86),(R (R Z7796 u31 31) u64 64),(R u1 Z389 1)⟩,⟨Z1341,(R (R Z5166 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2224,Z6010,Z2224,Z2224⟩,⟨(R u121 Z2933 121),(R Z7030 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z644,Z4280,Z644,Z644⟩,⟨(R u32 Z1513 32),Z5338,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2428,Z6310,Z2428,Z2428⟩,⟨Z3202,(R Z7201 u64 64),Z3202,Z3202⟩⟩,⟨⟨Z935,Z4512,Z935,Z935⟩,⟨(R u4 Z1836 4),Z5525,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2634,(R Z6581 u31 31),Z2634,Z2634⟩,⟨Z3427,(R Z7433 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R Z7467 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),Z4636,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z5571,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2679,(R Z6650 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z207 65),Z3797,(R Z7687 u64 64),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),(R (R Z5083 u22 22) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2073,Z5824,Z2073,Z2073⟩,⟨(R u117 Z2834 117),Z6912,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4164 u22 22) u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1389,(R (R Z5186 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u42 Z2254 42),Z6110,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z2953 57),Z7108,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4334,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5402,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u46 Z2469 46),Z6410,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3258,Z7267,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,Z7520,(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z4672,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,Z5681,Z1963,Z1963⟩,⟨(R u53 Z2721 53),(R Z6730 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,Z3854,Z7718,Z281⟩,⟨(R u121 Z1279 121),(R (R Z5103 u22 22) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2138 42),Z5848,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2895,Z6938,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4184 u22 22) u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1423,Z5277,Z1423,Z1423⟩,⟨Z2339,(R Z6168 u64 64),Z2339,Z2339⟩,⟨(R u57 Z3014 57),Z7149,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4394,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1750,Z5447,Z1750,Z1750⟩,⟨(R Z2504 u110 110),Z6481,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3321,Z7332,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,(R Z7599 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1156,Z4706,Z1156,Z1156⟩,⟨(R u103 Z2014 103),(R Z5702 u124 124),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2740 117),(R Z6828 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3880,(R Z7767 u64 64),(R u4 Z353 4)⟩,⟨Z1327,(R (R (R Z5135 u22 22) u86 86) u124 124),Z1327,Z1327⟩,⟨Z2202,Z5958,Z2202,Z2202⟩,⟨(R u57 Z2914 57),Z6990,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4240,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1484,Z5308,Z1484,Z1484⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6246,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7185,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z887 u22 22),Z4488,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u103 Z1803 103),Z5490,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2598,(R Z6529 u64 64),Z2598,Z2598⟩,⟨Z3378,Z7399,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3739,Z7646,(R u68 Z165 68)⟩,⟨Z1181,(R (R Z5064 u22 22) u86 86),Z1181,Z1181⟩,⟨(R Z2054 u39 39),Z5806,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u53 Z2759 53),(R Z6882 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4130 u22 22) u86 86),(R Z7807 u64 64),(R u1 Z404 1)⟩,⟨(R Z1366 u31 31),(R (R Z5170 u22 22) u86 86),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2230,Z6034,Z2230,Z2230⟩,⟨(R u121 Z2937 121),Z7038,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4288,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1536 78),Z5359,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2433,Z6326,Z2433,Z2433⟩,⟨(R Z3208 u110 110),(R Z7229 u31 31),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z942,Z4598,Z942,Z942⟩,⟨(R u68 Z1851 68),Z5530,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2648,(R Z6594 u31 31),Z2648,Z2648⟩,⟨Z3488,Z7438,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,Z7477,(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z4644,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),(R Z5578 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2690,Z6666,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z214 65),Z3809,Z7694,(R u65 Z214 65)⟩,⟨(R u57 Z1250 57),(R (R Z5087 u22 22) u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5829 u124 124),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6920,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z517,(R (R Z4170 u22 22) u86 86),Z517,Z517⟩,⟨Z1393,(R (R (R Z5190 u22 22) u86 86) u124 124),Z1393,Z1393⟩,⟨Z2275,Z6122,Z2275,Z2275⟩,⟨(R u121 Z2977 121),Z7120,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4354,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1659,Z5407,Z1659,Z1659⟩,⟨Z2486,Z6430,Z2486,Z2486⟩,⟨Z3263,Z7284,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3617,(R Z7530 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),Z4680,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1972 u110 110),Z5685,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2725 53),Z6745,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u103 Z323 103),Z3861,(R Z7726 u64 64),(R u103 Z323 103)⟩,⟨Z1293,(R (R Z5109 u22 22) u86 86),Z1293,Z1293⟩,⟨(R u42 Z2145 42),Z5855,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2900,Z6943,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z563 4),Z4194,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1444 u124 124),Z5286,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2346 u110 110),Z6190,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z3038 121),Z7165,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4406,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1763 u106 106),Z5452,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6492 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3339,(R Z7342 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3710,(R Z7632 u64 64),(R u4 Z152 4)⟩,⟨Z1161,Z4714,Z1161,Z1161⟩,⟨(R u103 Z2024 103),Z5789,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2745 117),Z6837,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3884,(R Z7773 u31 31),(R u68 Z367 68)⟩,⟨Z1331,(R (R Z5158 u22 22) u86 86),Z1331,Z1331⟩,⟨Z2213,Z5974,Z2213,Z2213⟩,⟨(R u57 Z2921 57),(R Z7000 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4250,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1496,Z5319,Z1496,Z1496⟩,⟨(R u15 Z2405 15),Z6270,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7191,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z899,Z4498,Z899,Z899⟩,⟨Z1818,(R Z5496 u124 124),Z1818,Z1818⟩,⟨Z2606,Z6538,Z2606,Z2606⟩,⟨Z3412,(R Z7414 u31 31),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3756,(R Z7651 u64 64),(R u68 Z169 68)⟩,⟨(R u32 Z1191 32),(R (R Z5068 u22 22) u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u103 Z2058 103),Z5812,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2782 117),Z6886,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4136 u22 22) u86 86),(R Z7816 u64 64),(R u65 Z422 65)⟩,⟨Z1373,(R (R Z5174 u22 22) u86 86),Z1373,Z1373⟩,⟨Z2235,Z6054,Z2235,Z2235⟩,⟨(R u121 Z2941 121),Z7053,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4298,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1592,(R Z5387 u124 124),Z1592,Z1592⟩,⟨(R u103 Z2441 103),(R Z6346 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7243,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z956,Z4608,Z956,Z956⟩,⟨(R u68 Z1859 68),Z5555,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2661,Z6602,Z2661,Z2661⟩,⟨Z3495,(R Z7443 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R Z7482 u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),Z4652,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u46 Z1935 46),Z5583,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2704,(R Z6685 u64 64),Z2704,Z2704⟩⟩,⟨⟨Z228,Z3828,(R Z7699 u31 31),Z228⟩,⟨Z1256,(R (R Z5094 u22 22) u86 86),Z1256,Z1256⟩,⟨(R u57 Z2102 57),(R Z5835 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6925,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4176 u22 22) u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1400 32),Z5200,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6132,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3000 57),(R Z7127 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4364,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1694 65),Z5414,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2490,Z6450,Z2490,Z2490⟩,⟨Z3304,Z7295,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3635,Z7568,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),Z4686,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1976 u110 110),Z5693,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2731 53),Z6782,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3866,(R Z7738 u31 31),(R u4 Z339 4)⟩,⟨Z1305,(R (R Z5113 u22 22) u86 86),Z1305,Z1305⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5860 u124 124),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z2904,Z6971,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z577 68),Z4206,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1464,Z5292,Z1464,Z1464⟩,⟨(R u46 Z2351 46),Z6210,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3060,Z7173,Z3060,Z3060⟩⟩,⟨⟨(R u65 Z845 65),Z4414,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,Z5481,Z1779,Z1779⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6498 u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3353,(R Z7361 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3724,Z7637,(R u4 Z156 4)⟩,⟨Z1166,(R Z4726 u124 124),Z1166,Z1166⟩,⟨(R u103 Z2028 103),Z5795,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2750 117),(R (R Z6855 u31 31) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3926,(R Z7788 u31 31),(R u68 Z377 68)⟩,⟨Z1337,(R (R (R Z5162 u22 22) u86 86) u124 124),Z1337,Z1337⟩,⟨Z2220,Z5990,Z2220,Z2220⟩,⟨(R u57 Z2929 57),(R Z7015 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4260,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1500,Z5326,Z1500,Z1500⟩,⟨Z2413,Z6294,Z2413,Z2413⟩,⟨Z3158,Z7195,Z3158,Z3158⟩⟩,⟨⟨Z914,Z4505,Z914,Z914⟩,⟨(R u4 Z1828 4),(R Z5506 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2610,(R Z6566 u64 64),Z2610,Z2610⟩,⟨Z3418,(R Z7425 u31 31),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3775,(R Z7658 u31 31),(R u68 Z173 68)⟩,⟨Z1215,(R (R Z5072 u22 22) u86 86),Z1215,Z1215⟩,⟨(R u103 Z2064 103),Z5816,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2805 u86 86),Z6902,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4144 u22 22) u86 86),Z7835,(R u65 Z430 65)⟩,⟨Z1377,(R (R Z5178 u22 22) u86 86),Z1377,Z1377⟩,⟨Z2239,Z6074,Z2239,Z2239⟩,⟨(R u121 Z2945 121),Z7071,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4306,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1601 u96 96),Z5392,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u46 Z2455 46),Z6362,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3243,(R Z7248 u31 31),Z3243,Z3243⟩⟩,⟨⟨Z966,Z4616,Z966,Z966⟩,⟨(R u68 Z1864 68),Z5562,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z6622,Z2666,Z2666⟩,⟨Z3503,Z7450,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R (R Z7460 u31 31) u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),Z4626,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5568,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2672,Z6636,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z186 1),Z3787,Z7679,(R u1 Z186 1)⟩,⟨(R Z1233 u96 96),(R (R Z5080 u22 22) u86 86),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2070,Z5821,Z2070,Z2070⟩,⟨(R u53 Z2817 53),Z6909,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4159 u22 22) u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1386,(R (R Z5183 u22 22) u86 86),Z1386,Z1386⟩,⟨(R u42 Z2245 42),(R Z6098 u64 64),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z2950 57),Z7083,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4316,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1618 32),Z5397,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2463,Z6394,Z2463,Z2463⟩,⟨Z3255,(R Z7262 u31 31),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R Z7503 u31 31),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z4666,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1954,Z5678,Z1954,Z1954⟩,⟨(R Z2716 u124 124),(R Z6710 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u78 Z263 78),Z3837,Z7710,(R u78 Z263 78)⟩,⟨(R u121 Z1274 121),(R (R (R Z5099 u22 22) u86 86) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z5843,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2883 u64 64),Z6935,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4181 u22 22) u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1413 32),Z5228,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2321,Z6158,Z2321,Z2321⟩,⟨(R u57 Z3011 57),Z7134,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4386,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u42 Z1729 42),Z5424,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2501 u110 110),Z6470,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7301,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3649,Z7586,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,Z4702,Z1135,Z1135⟩,⟨(R u103 Z2010 103),(R Z5699 u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2737 117),Z6818,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3876,(R Z7758 u64 64),(R u4 Z347 4)⟩,⟨Z1317,(R (R Z5132 u22 22) u86 86),Z1317,Z1317⟩,⟨Z2194,(R Z5869 u124 124),Z2194,Z2194⟩,⟨Z2909,(R Z6983 u31 31),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z587 68),Z4230,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1473 u31 31),Z5303,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u46 (R u42 Z2360 42) 46),(R Z6230 u64 64),(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨Z3076,Z7180,Z3076,Z3076⟩⟩,⟨⟨Z864,Z4480,Z864,Z864⟩,⟨(R u103 Z1792 103),Z5486,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2582,Z6514,Z2582,Z2582⟩,⟨Z3373,(R Z7391 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,(R Z7643 u31 31),(R u68 Z162 68)⟩,⟨Z1177,(R (R Z5058 u22 22) u86 86),Z1177,Z1177⟩,⟨(R Z2051 u39 39),Z5802,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u53 Z2755 53),Z6871,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4126 u22 22) u86 86),Z7798,(R u1 Z392 1)⟩,⟨Z1349,(R (R Z5167 u22 22) u86 86),Z1349,Z1349⟩,⟨Z2225,Z6018,Z2225,Z2225⟩,⟨(R u121 Z2934 121),(R Z7035 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z645,Z4282,Z645,Z645⟩,⟨(R (R Z1525 u14 14) u22 22),Z5339,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u103 Z2429 103),(R Z6314 u31 31),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R Z3205 u110 110),Z7220,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z938,Z4592,Z938,Z938⟩,⟨(R u4 Z1837 4),Z5526,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,(R Z6582 u31 31),Z2635,Z2635⟩,⟨Z3430,Z7434,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R Z7473 u64 64),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R Z4638 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5574 u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2680,Z6654,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z208 65),Z3799,(R Z7688 u31 31),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R (R Z5084 u22 22) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2076,(R Z5825 u124 124),Z2076,Z2076⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6914,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z493,(R (R Z4165 u22 22) u86 86),Z493,Z493⟩,⟨Z1390,(R (R (R Z5187 u22 22) u86 86) u124 124),Z1390,Z1390⟩,⟨(R u42 Z2258 42),Z6112,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7109 u31 31),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u15 Z709 15),Z4336,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5403,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2472,(R Z6414 u31 31),Z2472,Z2472⟩,⟨Z3259,(R Z7271 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z7521 u64 64),(R u65 Z34 65)⟩,⟨Z1018,Z4674,Z1018,Z1018⟩,⟨Z1966,Z5682,Z1966,Z1966⟩,⟨(R u53 Z2722 53),Z6734,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3858,Z7720,(R Z304 u39 39)⟩,⟨(R u121 Z1280 121),(R (R Z5106 u22 22) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2140 42),(R Z5850 u124 124),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2896,Z6939,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4186 u22 22) u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1441 u96 96),Z5278,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2342 u110 110),Z6174,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3015 57),(R Z7151 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4396,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1760 u106 106),Z5448,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2506 u110 110),Z6482,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3325,Z7333,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,(R Z7602 u31 31),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1157,Z4708,Z1157,Z1157⟩,⟨(R u103 Z2018 103),Z5703,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2741 117),Z6829,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3881,(R Z7768 u64 64),(R u68 Z361 68)⟩,⟨Z1328,(R (R Z5136 u22 22) u86 86),Z1328,Z1328⟩,⟨Z2207,Z5962,Z2207,Z2207⟩,⟨(R u57 Z2917 57),(R Z6991 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z595,(R Z4242 u124 124),Z595,Z595⟩,⟨Z1485,(R Z5310 u124 124),Z1485,Z1485⟩,⟨Z2401,Z6250,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7187 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z888,Z4490,Z888,Z888⟩,⟨Z1805,Z5492,Z1805,Z1805⟩,⟨Z2600,(R Z6530 u64 64),Z2600,Z2600⟩,⟨Z3380,Z7400,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3741,Z7647,(R u68 Z166 68)⟩,⟨Z1182,(R (R Z5065 u22 22) u86 86),Z1182,Z1182⟩,⟨(R Z2055 u39 39),(R Z5808 u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2761 53),(R Z6883 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4132 u22 22) u86 86),Z7809,(R u65 Z415 65)⟩,⟨Z1368,(R (R Z5171 u22 22) u86 86),Z1368,Z1368⟩,⟨Z2232,Z6042,Z2232,Z2232⟩,⟨(R u121 Z2938 121),(R Z7044 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4290,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1545 78),Z5362,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u103 Z2435 103),Z6330,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3209 u110 110),Z7235,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z948,Z4599,Z948,Z948⟩,⟨(R u68 Z1853 68),Z5531,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,(R (R Z6597 u31 31) u64 64),Z2649,Z2649⟩,⟨Z3489,Z7439,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R Z7478 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),Z4646,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z5579,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2691,(R Z6670 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z218 65),Z3823,Z7695,(R u65 Z218 65)⟩,⟨(R u57 Z1251 57),(R (R Z5088 u22 22) u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5830,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 Z2845 117),Z6921,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z529,(R (R Z4172 u22 22) u86 86),Z529,Z529⟩,⟨Z1394,(R (R (R Z5191 u22 22) u86 86) u124 124),Z1394,Z1394⟩,⟨(R (R Z2289 u106 106) u124 124),Z6124,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z2979 121),Z7122,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4356,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u1 Z1663 1),Z5408,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z6432,Z2487,Z2487⟩,⟨Z3292,(R Z7286 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3618,(R (R Z7538 u31 31) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4682 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1973,Z5686,Z1973,Z1973⟩,⟨(R u53 Z2726 53),Z6756,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3862,(R Z7731 u64 64),(R Z328 u79 79)⟩,⟨Z1299,(R (R Z5110 u22 22) u86 86),Z1299,Z1299⟩,⟨(R u46 (R u42 Z2147 42) 46),Z5856,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z2901,(R Z6945 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z564 4),Z4196,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5287,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2347,Z6194,Z2347,Z2347⟩,⟨(R u121 Z3039 121),(R Z7166 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4408,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1764 u106 106),Z5474,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6493,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3341,(R Z7344 u31 31),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3716,Z7633,(R u4 Z153 4)⟩,⟨Z1163,Z4716,Z1163,Z1163⟩,⟨(R u103 Z2025 103),Z5792,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2747 117),(R Z6838 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3885,(R (R Z7775 u31 31) u64 64),(R u68 Z371 68)⟩,⟨Z1334,(R (R Z5159 u22 22) u86 86),Z1334,Z1334⟩,⟨Z2216,Z5978,Z2216,Z2216⟩,⟨(R u57 Z2922 57),(R Z7003 u31 31),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z614 15),Z4252,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1497,Z5320,Z1497,Z1497⟩,⟨Z2407,Z6274,Z2407,Z2407⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7192,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z905,Z4500,Z905,Z905⟩,⟨(R u4 Z1822 4),(R Z5500 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2607,Z6546,Z2607,Z2607⟩,⟨Z3413,(R Z7422 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3758,(R Z7654 u31 31),(R u68 Z170 68)⟩,⟨(R u32 Z1200 32),(R (R Z5069 u22 22) u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u103 Z2059 103),Z5813,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2784 117),(R Z6892 u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4141 u22 22) u86 86),(R Z7817 u64 64),(R u65 Z424 65)⟩,⟨Z1374,(R (R (R Z5175 u22 22) u86 86) u124 124),Z1374,Z1374⟩,⟨Z2236,Z6058,Z2236,Z2236⟩,⟨(R u121 Z2942 121),(R Z7067 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4300,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1594,Z5389,Z1594,Z1594⟩,⟨(R u103 Z2444 103),(R Z6348 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7245,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z958,(R Z4610 u124 124),Z958,Z958⟩,⟨(R u68 Z1860 68),Z5557,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,Z6606,Z2662,Z2662⟩,⟨Z3496,(R Z7444 u31 31),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R Z7487 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),Z4656,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,(R Z5584 u124 124),Z1937,Z1937⟩,⟨Z2705,(R Z6686 u64 64),Z2705,Z2705⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3829,(R Z7700 u31 31),(R (R Z249 u14 14) u22 22)⟩,⟨(R u121 Z1265 121),(R (R Z5095 u22 22) u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),(R Z5836 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2859,Z6926,Z2859,Z2859⟩⟩,⟨⟨Z543,(R (R (R Z4177 u22 22) u86 86) u124 124),Z543,Z543⟩,⟨(R u32 Z1401 32),Z5201,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2293 u124 124),Z6138,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3001 57),(R Z7128 u31 31),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4366,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u65 Z1700 65),(R Z5415 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2497,Z6454,Z2497,Z2497⟩,⟨(R (R Z3312 u96 96) u124 124),Z7296,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3642,Z7576,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),Z4688,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2004 103),Z5694,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2732 53),Z6783,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3868,(R (R Z7740 u31 31) u64 64),(R u4 Z340 4)⟩,⟨Z1310,(R (R Z5114 u22 22) u86 86),Z1310,Z1310⟩,⟨(R u42 Z2156 42),(R Z5861 u124 124),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2905,Z6972,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z580 68),Z4222,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1469 u31 31),Z5296,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u46 (R u42 Z2353 42) 46),Z6213,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨Z3072,Z7176,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z849 65),Z4416,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u39 39),Z5482,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6501,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3355,(R Z7367 u31 31),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,Z7638,(R u4 Z157 4)⟩,⟨Z1167,(R Z4728 u124 124),Z1167,Z1167⟩,⟨(R u103 Z2029 103),Z5796,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2751 117),Z6858,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4121 u22 22) u86 86),(R Z7789 u31 31),(R u68 Z378 68)⟩,⟨Z1338,(R (R Z5163 u22 22) u86 86),Z1338,Z1338⟩,⟨Z2221,Z5998,Z2221,Z2221⟩,⟨(R u121 Z2930 121),(R Z7021 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4266,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1501 32),Z5328,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u15 Z2414 15),Z6298,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3180 u64 64),Z7196,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z915 u86 86),Z4506,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1831 4),(R Z5507 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,(R Z6568 u64 64),Z2611,Z2611⟩,⟨Z3420,Z7428,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3776,(R (R Z7659 u31 31) u64 64),(R u68 Z174 68)⟩,⟨Z1218,(R (R Z5073 u22 22) u86 86),Z1218,Z1218⟩,⟨(R u103 Z2065 103),Z5817,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2806,Z6905,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4154 u22 22) u86 86),(R Z7836 u64 64),(R u65 Z431 65)⟩,⟨Z1379,(R (R Z5179 u22 22) u86 86),Z1379,Z1379⟩,⟨Z2240,Z6078,Z2240,Z2240⟩,⟨Z2946,Z7072,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z699 78),Z4308,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5393,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u46 Z2456 46),Z6370,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3244,Z7254,Z3244,Z3244⟩⟩,⟨⟨Z967,Z4618,Z967,Z967⟩,⟨Z1871,Z5564,Z1871,Z1871⟩,⟨Z2667,(R Z6626 u64 64),Z2667,Z2667⟩,⟨Z3505,(R Z7452 u64 64),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3563,Z7462,(R u1 Z13 1)⟩,⟨(R u4 Z976 4),Z4628,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),(R Z5569 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2677,Z6642,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z202 65),Z3789,(R Z7681 u64 64),(R u65 Z202 65)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5081 u22 22) u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2071,Z5822,Z2071,Z2071⟩,⟨(R u53 Z2821 53),Z6910,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4160 u22 22) u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1387,(R (R (R Z5184 u22 22) u86 86) u124 124),Z1387,Z1387⟩,⟨Z2248,(R Z6100 u64 64),Z2248,Z2248⟩,⟨(R u57 Z2951 57),Z7089,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4322,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1620 32),Z5399,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u46 Z2465 46),(R Z6398 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3256,(R (R Z7264 u31 31) u64 64),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R Z7511 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z4668,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1957,Z5679,Z1957,Z1957⟩,⟨(R Z2717 u124 124),Z6716,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u78 Z269 78),Z3840,(R Z7711 u64 64),(R u78 Z269 78)⟩,⟨(R u121 Z1276 121),(R (R Z5100 u22 22) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u106 106),Z5845,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2891,Z6936,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4182 u22 22) u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1418,Z5234,Z1418,Z1418⟩,⟨Z2334,Z6162,Z2334,Z2334⟩,⟨(R u57 Z3012 57),(R Z7136 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z767 15),Z4388,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1735,Z5425,Z1735,Z1735⟩,⟨(R Z2502 u110 110),Z6474,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3317,Z7304,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3651,(R Z7587 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1151 u31 31),Z4703,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u103 Z2012 103),Z5700,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2738 117),Z6819,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3877,Z7760,(R u4 Z351 4)⟩,⟨Z1325,(R (R Z5133 u22 22) u86 86),Z1325,Z1325⟩,⟨Z2196,(R Z5872 u124 124),Z2196,Z2196⟩,⟨Z2910,Z6984,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z589 68),Z4234,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1475,(R Z5304 u124 124),Z1475,Z1475⟩,⟨(R u46 Z2362 46),(R Z6232 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3077 u64 64),Z7181,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z879,Z4482,Z879,Z879⟩,⟨(R u103 Z1796 103),Z5487,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2584,Z6515,Z2584,Z2584⟩,⟨Z3375,(R Z7396 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,Z7644,(R u68 Z163 68)⟩,⟨Z1178,(R (R Z5059 u22 22) u86 86),Z1178,Z1178⟩,⟨(R Z2052 u39 39),(R Z5804 u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2756 53),(R Z6873 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4127 u22 22) u86 86),(R Z7802 u64 64),(R u1 Z398 1)⟩,⟨(R Z1363 u31 31),(R (R Z5168 u22 22) u86 86),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2226,Z6022,Z2226,Z2226⟩,⟨(R u121 Z2935 121),(R Z7036 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4284,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u78 Z1532 78),Z5355,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2430,Z6318,Z2430,Z2430⟩,⟨Z3206,Z7227,Z3206,Z3206⟩⟩,⟨⟨Z940,Z4594,Z940,Z940⟩,⟨(R u4 Z1838 4),Z5528,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2639,(R Z6590 u31 31),Z2639,Z2639⟩,⟨Z3462,(R Z7435 u31 31),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,Z7474,(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R Z4640 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5575,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2681,Z6656,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z212 65),Z3803,Z7691,(R u65 Z212 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z5085 u22 22) u86 86) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2082,Z5826,Z2082,Z2082⟩,⟨(R u117 Z2836 117),(R Z6916 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4166 u22 22) u86 86),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1391,(R (R Z5188 u22 22) u86 86),Z1391,Z1391⟩,⟨Z2267,Z6114,Z2267,Z2267⟩,⟨(R u57 Z2955 57),(R Z7117 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4344,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5404,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R Z2479 u64 64),Z6418,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3260,(R Z7277 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7525,Z35⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨Z1969,Z5683,Z1969,Z1969⟩,⟨(R u53 Z2723 53),Z6737,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u103 Z311 103),Z3859,(R Z7722 u64 64),(R u103 Z311 103)⟩,⟨Z1288,(R (R Z5107 u22 22) u86 86),Z1288,Z1288⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z5851 u124 124),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z2897,Z6940,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4188 u22 22) u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5283,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2344 u110 110),Z6182,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z3036 121),(R Z7162 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4398,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1761,Z5450,Z1761,Z1761⟩,⟨Z2507,Z6486,Z2507,Z2507⟩,⟨Z3331,(R Z7334 u31 31),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,(R (R Z7604 u31 31) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1158,(R Z4710 u124 124),Z1158,Z1158⟩,⟨(R u103 Z2021 103),(R Z5705 u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2742 117),Z6831,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3882,(R Z7769 u31 31),(R u68 Z365 68)⟩,⟨Z1329,(R (R Z5137 u22 22) u86 86),Z1329,Z1329⟩,⟨Z2210,Z5966,Z2210,Z2210⟩,⟨(R u57 Z2918 57),(R Z6992 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z599,Z4246,Z599,Z599⟩,⟨Z1487,Z5312,Z1487,Z1487⟩,⟨Z2402,(R Z6258 u31 31),Z2402,Z2402⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7189,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z892,Z4496,Z892,Z892⟩,⟨(R u103 Z1808 103),Z5493,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2601,(R Z6531 u64 64),Z2601,Z2601⟩,⟨Z3382,Z7401,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3745,Z7649,(R u68 Z167 68)⟩,⟨(R u32 Z1187 32),(R (R Z5066 u22 22) u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2056,Z5809,Z2056,Z2056⟩,⟨(R u117 Z2780 117),Z6884,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4133 u22 22) u86 86),Z7810,(R u65 Z418 65)⟩,⟨Z1370,(R (R Z5172 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2233,Z6046,Z2233,Z2233⟩,⟨(R u121 Z2939 121),Z7048,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4294,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5382,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u103 Z2438 103),Z6338,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3211,(R Z7237 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z952,Z4600,Z952,Z952⟩,⟨(R u68 Z1854 68),Z5551,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2659,(R (R Z6598 u31 31) u64 64),Z2659,Z2659⟩,⟨Z3491,Z7441,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,Z7480,(R u65 Z22 65)⟩,⟨(R u4 Z990 4),Z4648,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R Z5581 u124 124),Z1924,Z1924⟩,⟨Z2693,Z6678,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z219 65),Z3826,(R Z7696 u64 64),(R u65 Z219 65)⟩,⟨(R u57 Z1253 57),(R (R Z5090 u22 22) u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),(R Z5832 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6923 u31 31),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z535,(R (R Z4173 u22 22) u86 86),Z535,Z535⟩,⟨(R u32 Z1395 32),(R (R Z5192 u22 22) u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2290 u106 106),Z6126,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2981 121),Z7123,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4358 u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1689 65),(R Z5409 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2488,Z6442,Z2488,Z2488⟩,⟨Z3293,(R Z7291 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3619,(R Z7565 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4683 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1974 u110 110),(R Z5690 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2728 53),Z6758,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z334,Z3863,(R Z7732 u64 64),Z334⟩,⟨Z1300,(R (R Z5111 u22 22) u86 86),Z1300,Z1300⟩,⟨(R u46 (R u42 Z2149 42) 46),Z5858,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z2902,(R Z6958 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z566 4),Z4198,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5289 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u46 (R u42 Z2349 42) 46),Z6202,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R u121 Z3040 121),(R Z7171 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4410 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5478 u124 124),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6494,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3351,Z7350,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3719,(R Z7634 u31 31),(R u4 Z154 4)⟩,⟨Z1164,(R Z4722 u124 124),Z1164,Z1164⟩,⟨(R u103 Z2026 103),(R Z5793 u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2748 117),(R Z6847 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3886,(R Z7782 u31 31),(R u68 Z372 68)⟩,⟨Z1335,(R (R Z5160 u22 22) u86 86),Z1335,Z1335⟩,⟨Z2217,Z5982,Z2217,Z2217⟩,⟨(R u57 Z2927 57),(R Z7006 u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4254,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1498,(R Z5324 u124 124),Z1498,Z1498⟩,⟨(R u15 Z2408 15),Z6286,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7193 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z911 u86 86),(R Z4502 u124 124),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1825 4),Z5501,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2608,Z6550,Z2608,Z2608⟩,⟨Z3415,Z7423,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3762,(R Z7655 u31 31),(R u68 Z171 68)⟩,⟨(R u32 Z1202 32),(R (R (R Z5070 u22 22) u86 86) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u103 Z2061 103),(R Z5814 u124 124),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2785 117),(R Z6900 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4142 u22 22) u86 86),(R Z7831 u64 64),(R u65 Z427 65)⟩,⟨Z1375,(R (R Z5176 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2237,Z6062,Z2237,Z2237⟩,⟨(R u121 Z2943 121),Z7068,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4302 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1597,Z5390,Z1597,Z1597⟩,⟨(R Z2450 u79 79),Z6350,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R Z3235 u31 31) u64 64),Z7246,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z961,(R Z4612 u124 124),Z961,Z961⟩,⟨(R u68 Z1862 68),Z5558,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2663,Z6610,Z2663,Z2663⟩,⟨Z3498,Z7447,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R Z7488 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),Z4658,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u46 Z1939 46),Z5586,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2713 u124 124),Z6702,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3830,(R Z7702 u31 31),(R Z250 u14 14)⟩,⟨(R u121 Z1268 121),(R (R Z5096 u22 22) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z5837,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z6929,Z2878,Z2878⟩⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4178 u22 22) u86 86) u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1405 32),Z5214,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6142,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3002 57),Z7129,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4368,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u65 Z1703 65),(R Z5416 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2498,Z6456,Z2498,Z2498⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7298 u31 31),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3644,(R Z7577 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z4694,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2005 103),(R Z5695 u124 124),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2734 53),Z6785,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3873,Z7743,(R u4 Z341 4)⟩,⟨Z1311,(R (R Z5129 u22 22) u86 86),Z1311,Z1311⟩,⟨(R u42 Z2160 42),(R Z5863 u124 124),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2906,(R Z6973 u31 31),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z581 68),Z4224,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1470 u31 31),Z5298,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u46 (R u42 Z2354 42) 46),Z6214,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨(R Z3073 u64 64),Z7177,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4418,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1788 u39 39),Z5483,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2560,Z6502,Z2560,Z2560⟩,⟨Z3357,(R (R Z7369 u31 31) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,Z7640,(R u4 Z158 4)⟩,⟨Z1169,Z4730,Z1169,Z1169⟩,⟨Z2030,Z5798,Z2030,Z2030⟩,⟨(R u117 Z2752 117),Z6860,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4122 u22 22) u86 86),(R (R Z7790 u31 31) u64 64),(R u68 Z379 68)⟩,⟨Z1339,(R (R Z5164 u22 22) u86 86),Z1339,Z1339⟩,⟨Z2222,Z6002,Z2222,Z2222⟩,⟨(R u121 Z2931 121),(R Z7026 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4268,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1504 32),Z5333,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u15 Z2417 15),Z6302,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3197,Z7197,Z3197,Z3197⟩⟩,⟨⟨(R Z916 u86 86),Z4508,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1833 4),Z5523,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,(R Z6570 u31 31),Z2613,Z2613⟩,⟨Z3422,Z7429,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z175,Z3778,(R Z7666 u64 64),Z175⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5074 u22 22) u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u103 Z2066 103),Z5818,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2807 53),Z6906,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,(R (R Z4156 u22 22) u86 86),(R Z7841 u64 64),Z436⟩,⟨Z1381,(R (R (R Z5180 u22 22) u86 86) u124 124),Z1381,Z1381⟩,⟨Z2241,Z6082,Z2241,Z2241⟩,⟨(R u57 Z2947 57),(R Z7073 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4310,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5394 u124 124),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u46 Z2458 46),Z6374,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3245,(R Z7256 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z968,Z4620,Z968,Z968⟩,⟨(R u53 Z1879 53),Z5565,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2668,(R Z6628 u64 64),Z2668,Z2668⟩,⟨Z3506,(R Z7455 u31 31),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38248 ok38248)
