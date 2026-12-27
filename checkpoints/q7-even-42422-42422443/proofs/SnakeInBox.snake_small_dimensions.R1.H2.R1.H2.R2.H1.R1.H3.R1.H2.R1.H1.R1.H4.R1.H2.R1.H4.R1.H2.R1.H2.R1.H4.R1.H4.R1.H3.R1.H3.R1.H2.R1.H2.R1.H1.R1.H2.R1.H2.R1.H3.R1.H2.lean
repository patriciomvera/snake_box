import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s15561 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 981897975981359182) (lf 155659) (lf 155659)) (lf 1482805) (lf 53332690001999) (lf 3391835)) (node (node (lf 1187857) (lf 1022435872064864268) (lf 1187857) (lf 1187857)) (lf 1564735) (lf 1941707) (lf 963883579015348302)) (node (node (lf 1269787) (lf 1044959919126413348) (lf 1269787) (lf 1269787)) (lf 14564335817) (lf 8523800631) (lf 117655261069356)) (node (node (lf 810740302977712260) (lf 140747018584078) (lf 810740302977712260) (lf 810740302977712260)) (lf 1008921229322158224) (lf 3383707) (lf 1144013269855240244))) (node (node (node (lf 1351813) (lf 1026943867054456916) (lf 1351813) (lf 1351813)) (lf 34638307581975) (lf 12986944728738332016672) (lf 3375473)) (node (node (lf 936836693155233932) (lf 1044959917650018318) (lf 936836693155233932) (lf 936836693155233932)) (lf 499745) (lf 8389500973) (lf 138546787516423)) (node (node (lf 10805797005) (lf 124807186989116) (lf 10805797005) (lf 10805797005)) (lf 5436448837) (lf 17248985305) (lf 918834384642424878)) (node (node (lf 335909) (lf 720658410059857942) (lf 335909) (lf 335909)) (lf 52232775721031) (lf 3195157) (lf 102262098264122))) (node (node (node (lf 1646727) (lf 8412724223781565628506) (lf 1646727) (lf 1646727)) (lf 11511025036863824265240) (lf 107598678076773038304280612) (lf 3408255)) (node (node (lf 83418980840614172431630340) (lf 1022424877619511318) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1026930679425286276) (lf 17114718415) (lf 981883680853491756)) (node (node (lf 10805764239) (lf 1044959921408114758) (lf 10805764239) (lf 10805764239)) (lf 43435743043599) (lf 2089211) (lf 125351037141038)) (node (node (lf 12550758539) (lf 882793494203629600) (lf 12550758539) (lf 12550758539)) (lf 53332287348821) (lf 3195173) (lf 8265069198701746569292))) (node (node (node (lf 7453250302387237781643) (lf 1135032458745348196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 9224218816401005428890) (lf 62129454243941) (lf 927841587856785462)) (node (node (lf 3825410071) (lf 1022418281220735008) (lf 3825410071) (lf 3825410071)) (lf 5436416071) (lf 1859795) (lf 1008918473160097836)) (node (node (lf 1319057) (lf 7674674273965792755724) (lf 1319057) (lf 1319057)) (lf 62127843434513) (lf 14093884496544365527102) (lf 837768494254080052)) (node (node (lf 925737) (lf 936849883871707192) (lf 925737) (lf 925737)) (lf 1126020317460381850) (lf 3522875) (lf 9298167931624653324364)))) (node (node (node (node (lf 1138823) (lf 9371954909019137376334) (lf 1138823) (lf 1138823)) (lf 33538661720085) (lf 69825364451415) (lf 3375457)) (node (node (lf 5435957263) (lf 1022399588314824718) (lf 5435957263) (lf 5435957263)) (lf 8523341879) (lf 1958091) (lf 117656804573268)) (node (node (lf 1269907) (lf 1044959919260631078) (lf 1269907) (lf 1269907)) (lf 6107537483) (lf 2089207) (lf 1144034160575987756)) (node (node (lf 56628540203047) (lf 6789122476433113088020) (lf 56628540203047) (lf 56628540203047)) (lf 6107603027) (lf 3260681) (lf 8265105215404137693238))) (node (node (node (lf 319495) (lf 126451354222676) (lf 319495) (lf 319495)) (lf 101717107859607) (lf 141302345375905) (lf 3424627)) (node (node (lf 1812127763) (lf 1022407285298987028) (lf 1812127763) (lf 1812127763)) (lf 13624713411) (lf 16980484301) (lf 102258474074156)) (node (node (lf 12684845197) (lf 1022431477373730878) (lf 12684845197) (lf 12684845197)) (lf 114912724082829) (lf 17248886969) (lf 1008908577555300398)) (node (node (lf 860201) (lf 7674737329858134196246) (lf 860201) (lf 860201)) (lf 103367511432038939215151126) (lf 3326229) (lf 963872582355566650))) (node (node (node (lf 1646737) (lf 9371954915616207143002) (lf 1646737) (lf 1646737)) (lf 833265998702641304) (lf 9003074085041039229124) (lf 8925855788)) (node (node (lf 1237015) (lf 124804636852246) (lf 1237015) (lf 1237015)) (lf 56630687899719) (lf 958515) (lf 918834384642424876)) (node (node (lf 12819062935) (lf 1044959922079203408) (lf 12819062935) (lf 12819062935)) (lf 114912858267791) (lf 14020088513050675347516) (lf 981902372551442478)) (node (node (lf 4094009357) (lf 1044923081460269088) (lf 4094009357) (lf 4094009357)) (lf 12691792317210304249880) (lf 3309873) (lf 1008918473160163404))) (node (node (node (lf 81000834017446539126980612) (lf 1144052852273938544) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 4094124077) (lf 1049465172316979368) (lf 102263641767994)) (node (node (lf 5972893717) (lf 1022431475360464928) (lf 5972893717) (lf 5972893717)) (lf 5973286981) (lf 8389566549) (lf 981897974504865836)) (node (node (lf 11476967587) (lf 1153029266142167052) (lf 11476967587) (lf 11476967587)) (lf 101553310987325458780586000) (lf 1153061709118619886) (lf 918833287546896436)) (node (node (lf 3959857203) (lf 7969876248729490063420) (lf 3959857203) (lf 3959857203)) (lf 8389402715) (lf 3342661) (lf 1144026463994773580)))) (node (node (node (node (lf 1597603) (lf 1135020364117442638) (lf 1597603) (lf 1597603)) (lf 103916265447573) (lf 1843297) (lf 3424615)) (node (node (lf 270353) (lf 1022408384407977998) (lf 270353) (lf 270353)) (lf 69823216705583) (lf 2056395) (lf 9060614228)) (node (node (lf 12550627475) (lf 1022435875017654328) (lf 12550627475) (lf 12550627475)) (lf 13758980235) (lf 17114783975) (lf 1144037459110920236)) (node (node (lf 1035920284480454790) (lf 7674674278363839266836) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14430134419) (lf 3244301) (lf 1135007169977909302))) (node (node (node (lf 1368199) (lf 8265123247394833252438) (lf 1368199) (lf 1368199)) (lf 9076653869361651925142) (lf 140752589553824) (lf 3449251)) (node (node (lf 14161191059) (lf 1022424877485293588) (lf 14161191059) (lf 14161191059)) (lf 8338874188302428700867) (lf 8523735143) (lf 123151745138732)) (node (node (lf 12684796045) (lf 1022431477776384068) (lf 12684796045) (lf 12684796045)) (lf 8707800064226900869260) (lf 1153056760913526968) (lf 112157702848558)) (node (node (lf 15637749927) (lf 738678306127511584) (lf 15637749927) (lf 15637749927)) (lf 135804250415255) (lf 3277079) (lf 9298140900131284402234))) (node (node (node (lf 7379454317793767374980) (lf 9298194960918998990938) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 94905178124558541550665770) (lf 108203214782563847118798918) (lf 8926396460)) (node (node (lf 118209782161559) (lf 1022420479841370138) (lf 118209782161559) (lf 118209782161559)) (lf 118211393151171) (lf 111830139851395718072385586) (lf 102260219002924)) (node (node (lf 104464343318678) (lf 140752723837016) (lf 104464343318678) (lf 104464343318678)) (lf 8781587041621250719886) (lf 9445872513900345131196) (lf 1135026961187029038)) (node (node (lf 4228243471) (lf 828753597209968678) (lf 4228243471) (lf 4228243471)) (lf 15101272265) (lf 3408183) (lf 1135019264605585484))) (node (node (node (lf 918813498284261508) (lf 1022401787203895308) (lf 918813498284261508) (lf 918813498284261508)) (lf 68723570860077) (lf 909411) (lf 1135009369739460666)) (node (node (lf 10268893333) (lf 140752723378208) (lf 10268893333) (lf 10268893333)) (lf 7047159881) (lf 2072821) (lf 117653516222508)) (node (node (lf 12013887651) (lf 7674566188674247294990) (lf 12013887651) (lf 12013887651)) (lf 114912858316945) (lf 17249067261) (lf 1026919677798547508)) (node (node (lf 12148170915) (lf 936857580453101638) (lf 12148170915) (lf 12148170915)) (lf 6510256205) (lf 3211601) (lf 1135020364117213262)))) (node (node (node (node (lf 303109) (lf 1008926169741606996) (lf 303109) (lf 303109)) (lf 9002839869819446395028) (lf 53332690018337) (lf 3359083)) (node (node (lf 10805715087) (lf 1022425976594284558) (lf 10805715087) (lf 10805715087)) (lf 139650796044470) (lf 8389533805) (lf 1135026961925505114)) (node (node (lf 12550627467) (lf 1022421581634715708) (lf 12550627467) (lf 12550627467)) (lf 14698504387) (lf 16577781943) (lf 139646433361964)) (node (node (lf 1384489) (lf 936830092662407188) (lf 1384489) (lf 1384489)) (lf 5973385237) (lf 3211535) (lf 8043708259921224646714))) (node (node (node (lf 79791760605869320014184452) (lf 9371954913417183887446) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 3825655861) (lf 1892579) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 140752723279892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97926681115943860034904068) (lf 8523735087) (lf 837768490630152236)) (node (node (lf 103364428988556) (lf 140752723673156) (lf 103364428988556) (lf 103364428988556)) (lf 1695823) (lf 1040507) (lf 113257214492718)) (node (node (lf 1044936279962468516) (lf 8560118000500578123808) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 9076770979996205891734) (lf 3178785) (lf 9298194943326812946490))) (node (node (node (lf 1812062219) (lf 1035951067114553440) (lf 1812062219) (lf 1812062219)) (lf 105016045559979) (lf 9076870068535266394278) (lf 8926396462)) (node (node (lf 14429905047) (lf 1022435873004388378) (lf 14429905047) (lf 14429905047)) (lf 8486466154191170060422) (lf 2007219) (lf 1135009369000722476)) (node (node (lf 1318945) (lf 720652912501719052) (lf 1318945) (lf 1318945)) (lf 1712209) (lf 2089087) (lf 1144037459110920238)) (node (node (lf 385041) (lf 855785090578890808) (lf 385041) (lf 385041)) (lf 104576584825607806998102042) (lf 3359035) (lf 9298140910026889052236))) (node (node (node (lf 81605370723237347941498886) (lf 1022421578413490188) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12685107381) (lf 109412288176133264657432618) (lf 963882479503720524)) (node (node (lf 12416393365) (lf 1022424878559035428) (lf 12416393365) (lf 12416393365)) (lf 15638012103) (lf 16980549813) (lf 138546787287084)) (node (node (lf 88253503491431971867082756) (lf 6936723447322287325198) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1008921229322191048) (lf 141304291885280) (lf 1008905280094470196)) (node (lf 12282388627) (lf 1567320846489043020) (lf 3178841) (lf 9371909873022863589454))))) (node (node (node (node (node (lf 548875) (lf 9298140911126400680014) (lf 548875) (lf 548875)) (lf 33538930286629) (lf 69825498701911) (lf 3195229)) (node (node (lf 1140973581) (lf 124803965763596) (lf 1140973581) (lf 1140973581)) (lf 4228341815) (lf 1941675) (lf 981897977524863054)) (node (node (lf 1270064574753816586) (lf 140752723410980) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 15638077641) (lf 7986798679) (lf 1008926169741606956)) (node (node (lf 1026913085091496068) (lf 5903633724897170210836) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1008921229187940496) (lf 3178761) (lf 918834387058524214))) (node (node (node (lf 1613957) (lf 1035951066443415636) (lf 1613957) (lf 1613957)) (lf 93696104730989123407855654) (lf 141302345441489) (lf 3482023)) (node (node (lf 1204243) (lf 140752723230734) (lf 1204243) (lf 1204243)) (lf 466977) (lf 7315497005) (lf 139646903238768)) (node (node (lf 12684894363) (lf 1044959920737026108) (lf 12684894363) (lf 12684894363)) (lf 7315529805) (lf 16443580633) (lf 100061195714606)) (node (node (lf 3825541157) (lf 7674674279463350894614) (lf 3825541157) (lf 3825541157)) (lf 52232775720983) (lf 3227925) (lf 1135009369000935482))) (node (node (node (lf 1187973) (lf 8486511200076538052698) (lf 1187973) (lf 1187973)) (lf 12416639157) (lf 107598678076771388835266596) (lf 3441023)) (node (node (lf 10182981059645284720644) (lf 1022425977131155478) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1026932878448541828) (lf 7584161873) (lf 1008905279020367916)) (node (node (lf 12819112087) (lf 140752723689542) (lf 12819112087) (lf 12819112087)) (lf 52232104501263) (lf 2056411) (lf 7516880942)) (node (node (lf 102266058326154) (lf 7674737335355692335136) (lf 102266058326154) (lf 102266058326154)) (lf 103971162662587912732344344) (lf 3227941) (lf 927853680941187148))) (node (node (node (lf 1155085) (lf 1144039658134306916) (lf 1155085) (lf 1155085)) (lf 9224227823600260169882) (lf 13282160193960214593576) (lf 1008906381149601846)) (node (node (lf 5972893719) (lf 1022420480244023328) (lf 5972893719) (lf 5972893719)) (lf 5973286983) (lf 1859763) (lf 112157702848556)) (node (node (lf 1843361) (lf 8560117989505461846028) (lf 1843361) (lf 1843361)) (lf 62128917192781) (lf 115457101795695841518534718) (lf 9297996781644673400884)) (node (node (lf 11216124825265393434640) (lf 8560226100085774745656) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 1126020317460381850) (lf 3350935) (lf 9371954907919625748556)))) (node (node (node (node (lf 1204363) (lf 9298185947122674466894) (lf 1204363) (lf 1204363)) (lf 93091568025198314593337380) (lf 69825364451407) (lf 3375461)) (node (node (lf 2214731789) (lf 1022401787338113038) (lf 2214731789) (lf 2214731789)) (lf 8523341871) (lf 1958059) (lf 119855827861588)) (node (node (lf 1269899) (lf 1022420481854636088) (lf 1269899) (lf 1269899)) (lf 13893214411) (lf 2023655) (lf 1035951066443415596)) (node (node (lf 100616656707747) (lf 7674566191972782178324) (lf 100616656707747) (lf 100616656707747)) (lf 6107619411) (lf 3293449) (lf 8486466144289054965814))) (node (node (node (lf 581639) (lf 1135033558256894036) (lf 581639) (lf 581639)) (lf 105015642841255) (lf 140752589619408) (lf 3473779)) (node (node (lf 10134659219) (lf 1022418280415428628) (lf 10134659219) (lf 10134659219)) (lf 14161584323) (lf 8523751535) (lf 112155286683692)) (node (node (lf 10805747853) (lf 1022435875420307518) (lf 10805747853) (lf 10805747853)) (lf 114912724033677) (lf 17248755897) (lf 102262098051118)) (node (node (lf 7046897705) (lf 936831192174034966) (lf 7046897705) (lf 7046897705)) (lf 119311441748167) (lf 3162391) (lf 8265123232001670463546))) (node (node (node (lf 1384601) (lf 8486529214475047567450) (lf 1384601) (lf 1384601)) (lf 34638710399003) (lf 9003074085041039229092) (lf 9060073516)) (node (node (lf 10256632912558071889926) (lf 1022405086678351898) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 56630687948871) (lf 974947) (lf 1008906378532012076)) (node (node (lf 12819062927) (lf 140752723771472) (lf 12819062927) (lf 12819062927)) (lf 131405666967695) (lf 141304224719037) (lf 117655261069358)) (node (node (lf 33538124849165) (lf 140748226543648) (lf 33538124849165) (lf 33538124849165)) (lf 15101272279) (lf 3375413) (lf 1026932871938080844))) (node (node (node (lf 9887797121270329483268) (lf 1022395190134030348) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8389107771) (lf 893027) (lf 963872583899070522)) (node (node (lf 3825475609) (lf 1022435873407041568) (lf 3825475609) (lf 3825475609)) (lf 7047028805) (lf 7852564565) (lf 1008919572671741996)) (node (node (lf 12013838499) (lf 936825694615896076) (lf 12013838499) (lf 12013838499)) (lf 101553901283135817486237712) (lf 1153061709118619838) (lf 8043708256622689763380)) (node (node (lf 3959873587) (lf 8560181070686570725444) (lf 3959873587) (lf 3959873587)) (lf 6107603021) (lf 3260743) (lf 963883575726997582)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144027563506401358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 101716973625493) (lf 6510338129) (lf 3457383)) (node (node (lf 5436088337) (lf 1022420479036063758) (lf 5436088337) (lf 5436088337)) (lf 12819325111) (lf 1663147) (lf 138547525812308)) (node (node (lf 12550627467) (lf 124806918553656) (lf 12550627467) (lf 12550627467)) (lf 13893198019) (lf 17114783959) (lf 125351842578476)) (node (node (lf 8486322021408760414342) (lf 828743701605318676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14698569923) (lf 3260685) (lf 1144014369366868022))) (node (node (node (lf 1630343) (lf 981902374027870294) (lf 1630343) (lf 1630343)) (lf 9076626847213796245654) (lf 827491) (lf 3187075)) (node (node (lf 10403111059) (lf 1022431474555158548) (lf 10403111059) (lf 10403111059)) (lf 1613893) (lf 7449927759) (lf 125351036829740)) (node (node (lf 87971266199692) (lf 1022435875822960708) (lf 87971266199692) (lf 87971266199692)) (lf 1062963875027697804) (lf 1153056760913395896) (lf 1144026463994478638)) (node (node (lf 12416524453) (lf 7674593220167616217120) (lf 12416524453) (lf 12416524453)) (lf 1108004270019068102) (lf 3326231) (lf 8486511182484352008250))) (node (node (node (lf 1138699) (lf 1135026961187209306) (lf 1138699) (lf 1138699)) (lf 94905178124558541550665754) (lf 108203214782563847118798886) (lf 7516553223)) (node (node (lf 12282159251) (lf 1022421579353014298) (lf 12282159251) (lf 12282159251)) (lf 127008023044291) (lf 2023669) (lf 981886979388424236)) (node (node (lf 104464343318670) (lf 140753059471464) (lf 104464343318670) (lf 104464343318670)) (lf 1071971074416656526) (lf 1153060609606975676) (lf 1144034160575987758)) (node (node (lf 91277957943849737030778894) (lf 8560118003799113007142) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1008925627905540248) (lf 3424567) (lf 8265123241897275113548))) (node (node (node (lf 1171471) (lf 1022405085738827788) (lf 1171471) (lf 1171471)) (lf 4094074925) (lf 909355) (lf 1144016568994218042)) (node (node (lf 10805780631) (lf 1022408385884373028) (lf 10805780631) (lf 10805780631)) (lf 13490512069) (lf 2007269) (lf 119852807913516)) (node (node (lf 8338730055520019054755) (lf 720654012013346830) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 123709085573321) (lf 141304359002337) (lf 98963563380788)) (node (node (lf 12148170899) (lf 140750776680518) (lf 12148170899) (lf 12148170899)) (lf 8389402709) (lf 3244369) (lf 8043744299713359953998)))) (node (node (node (node (lf 565253) (lf 1035947767908483156) (lf 565253) (lf 565253)) (lf 9002857884217955877012) (lf 6510288977) (lf 3391851)) (node (node (lf 14026940559) (lf 1022431474152505358) (lf 14026940559) (lf 14026940559)) (lf 516153) (lf 7584194605) (lf 1026943869403299936)) (node (node (lf 14698111115) (lf 1022424880169648188) (lf 14698111115) (lf 14698111115)) (lf 14698504331) (lf 16577650871) (lf 1144052852273938476)) (node (node (lf 2751782949) (lf 1044916484390502420) (lf 2751782949) (lf 2751782949)) (lf 48933972254741) (lf 3244303) (lf 8412643141396086767674))) (node (node (node (lf 1187975) (lf 1035945569556414550) (lf 1187975) (lf 1187975)) (lf 3825655849) (lf 1859779) (lf 3441021)) (node (node (lf 1220629) (lf 1022405086409916438) (lf 1220629) (lf 1220629)) (lf 125907840311491) (lf 7449731119) (lf 918833285130780716)) (node (node (lf 103364831641740) (lf 1022431477910601798) (lf 103364831641740) (lf 103364831641740)) (lf 52232238784583) (lf 1007707) (lf 1144027563506122798)) (node (node (lf 3959791659) (lf 7674701306558673305632) (lf 3959791659) (lf 3959791659)) (lf 1108004270018969750) (lf 3211553) (lf 1135009369001164858))) (node (node (node (lf 9597722763) (lf 9298194964217533874272) (lf 9597722763) (lf 9597722763)) (lf 105016045559963) (lf 9076843046387410583718) (lf 9060614190)) (node (node (lf 7896026202252887867526) (lf 1044959918455324698) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8486466157489704943750) (lf 2023651) (lf 112155823800364)) (node (node (lf 6509830169) (lf 8560009903114404757516) (lf 6509830169) (lf 6509830169)) (lf 53331750412365) (lf 14093884496544902529118) (lf 126451354222638)) (node (node (lf 925743) (lf 8560145035292481929272) (lf 925743) (lf 925743)) (lf 137453652033738) (lf 3391803) (lf 8412724216084984234060))) (node (node (node (lf 13892722831) (lf 1022424876948422668) (lf 13892722831) (lf 13892722831)) (lf 16980091067) (lf 1958125) (lf 1008918475777507404)) (node (node (lf 14563877013) (lf 1022425978070679588) (lf 14563877013) (lf 14563877013)) (lf 14027399365) (lf 16443547829) (lf 139646433132588)) (node (node (lf 99517145063587) (lf 7305658328797149446158) (lf 99517145063587) (lf 99517145063587)) (lf 8265082710607389065360) (lf 3187075) (lf 9298167918430513791028)) (node (lf 12550824099) (lf 53332690034775) (lf 3211609) (lf 8265123242996786741326))))) (node (node (node (node (node (lf 1138821) (lf 9371927887421373104206) (lf 1138821) (lf 1138821)) (lf 33538930286613) (lf 69825498701903) (lf 3277151)) (node (node (lf 2214731791) (lf 140752723214348) (lf 2214731791) (lf 2214731791)) (lf 4228341807) (lf 1958115) (lf 1035941173053407310)) (node (node (lf 1270064576834265106) (lf 1022424878693253158) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 15638143177) (lf 7986798647) (lf 119854284357676)) (node (node (lf 8412526037914533249156) (lf 6789077440436839301140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1728595) (lf 3211529) (lf 8043708257722201391158))) (node (node (node (lf 122887) (lf 123152819290196) (lf 122887) (lf 122887)) (lf 105015777091751) (lf 123709622460577) (lf 3359091)) (node (node (lf 1543675923) (lf 1022401787740766228) (lf 1543675923) (lf 1543675923)) (lf 4765294659) (lf 16980484325) (lf 139647037456496)) (node (node (lf 10403094669) (lf 140752723607612) (lf 10403094669) (lf 10403094669)) (lf 5436448781) (lf 16443449529) (lf 918836583665713198)) (node (node (lf 7046766629) (lf 828744801116946454) (lf 7046766629) (lf 7046766629)) (lf 48934106488855) (lf 3277077) (lf 8043744288718243676218))) (node (node (node (lf 1253521) (lf 1008926170815397978) (lf 1253521) (lf 1253521)) (lf 12416622761) (lf 128108474179749) (lf 3473791)) (node (node (lf 12147925139) (lf 1022431474689376278) (lf 12147925139) (lf 12147925139)) (lf 1026932878649892996) (lf 13577312605488510992464) (lf 98963563118636)) (node (node (lf 12819112079) (lf 1022435876628267088) (lf 12819112079) (lf 12819112079)) (lf 114912858300615) (lf 2056379) (lf 138546787287086)) (node (node (lf 4094009381) (lf 936836689732173856) (lf 4094009381) (lf 4094009381)) (lf 12691760790363645214744) (lf 3309861) (lf 9298086866831360507980))) (node (node (node (lf 9887652990688889487364) (lf 1135033558256975974) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1548349) (lf 15638257893) (lf 918836587625283642)) (node (node (lf 2214797333) (lf 1022424878290599968) (lf 2214797333) (lf 2214797333)) (lf 7047028807) (lf 1728691) (lf 1144026463994478636)) (node (node (lf 2617548835) (lf 1153022669072302092) (lf 2617548835) (lf 2617548835)) (lf 62127843418129) (lf 141304358953151) (lf 7600977391653600460852)) (node (node (lf 1466419) (lf 1044936275599802424) (lf 1466419) (lf 1466419)) (lf 6510305365) (lf 3547567) (lf 1035940071998275660)))) (node (node (node (node (lf 1597579) (lf 1035941171509903438) (lf 1597579) (lf 1597579)) (lf 103915996995749) (lf 69825364418639) (lf 3457381)) (node (node (lf 139277) (lf 1022405085873045518) (lf 139277) (lf 139277)) (lf 34638576148527) (lf 1859787) (lf 123154362794068)) (node (node (lf 1532059) (lf 1022424879901212728) (lf 1532059) (lf 1532059)) (lf 13758980291) (lf 2023639) (lf 123152819290156)) (node (node (lf 127005875298467) (lf 720657310548230164) (lf 127005875298467) (lf 127005875298467)) (lf 14698602707) (lf 3326217) (lf 981884781841825846))) (node (node (node (lf 1171591) (lf 138546787516500) (lf 1171591) (lf 1171591)) (lf 105015642841239) (lf 123709555343520) (lf 3539315)) (node (node (lf 10403094675) (lf 1022420479438716948) (lf 10403094675) (lf 10403094675)) (lf 13624729795) (lf 7584211023) (lf 5637521452)) (node (node (lf 12684894357) (lf 124807321206846) (lf 12684894357) (lf 12684894357)) (lf 1062963875027697860) (lf 15638143161) (lf 112155823800366)) (node (node (lf 11342766245) (lf 1044917583902130198) (lf 11342766245) (lf 11342766245)) (lf 119311441748119) (lf 3211543) (lf 8486484160886587736122))) (node (node (node (lf 1646745) (lf 1026940569324912730) (lf 1646745) (lf 1646745)) (lf 33539064422427) (lf 9003056068993060733092) (lf 98964972404780)) (node (node (lf 10256777027746147745798) (lf 1022407285701640218) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 98530627489893313900199942) (lf 974899) (lf 918836583665713196)) (node (node (lf 12819030159) (lf 124809066037336) (lf 12819030159) (lf 12819030159)) (lf 1071971074416656582) (lf 141304224653501) (lf 1008926169741606958)) (node (node (lf 4228243495) (lf 8560118002699601379364) (lf 4228243495) (lf 4228243495)) (lf 14564384969) (lf 3424565) (lf 1035940071327039564))) (node (node (node (lf 13758472331) (lf 1022398488668962828) (lf 13758472331) (lf 13758472331)) (lf 33539064504365) (lf 1007725) (lf 981886982408585274)) (node (node (lf 5972959257) (lf 124805307940896) (lf 5972959257) (lf 5972959257)) (lf 5973352521) (lf 7852564533) (lf 1026933971449659436)) (node (node (lf 11476983971) (lf 1153035863212032012) (lf 11476983971) (lf 11476983971)) (lf 101553901350691461164236816) (lf 1153061709118554302) (lf 8265069185507607035956)) (node (node (lf 12282405043) (lf 936856480941473860) (lf 12282405043) (lf 12282405043)) (lf 8389353557) (lf 3342663) (lf 981897974504915022)))) (node (node (node (node (lf 106501) (lf 981902372551442516) (lf 106501) (lf 106501)) (lf 9002857885867424759972) (lf 6510338081) (lf 3539303)) (node (node (lf 663569) (lf 1022421578547707918) (lf 663569) (lf 663569)) (lf 17114325179) (lf 9224444023323630321834) (lf 1026938371845161046)) (node (node (lf 14698373275) (lf 1044959920468590648) (lf 14698373275) (lf 14698373275)) (lf 14698537163) (lf 17114783927) (lf 126451354222636)) (node (node (lf 1035927981128999046) (lf 7231970434992514236436) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 14698569875) (lf 3326221) (lf 8486421110491804434490))) (node (node (node (lf 204817) (lf 9371927891819419615318) (lf 204817) (lf 204817)) (lf 9076653868811560468630) (lf 843875) (lf 3219847)) (node (node (lf 12013723795) (lf 1022435872601735188) (lf 12013723795) (lf 12013723795)) (lf 55531042086981) (lf 7449927727) (lf 138546786975788)) (node (node (lf 103364831690900) (lf 124807723860036) (lf 103364831690900) (lf 103364831690900)) (lf 1062962225558880396) (lf 1108019664322756792) (lf 1026933971449659438)) (node (node (lf 15637749925) (lf 7674674284960909033504) (lf 15637749925) (lf 15637749925)) (lf 972895731106496662) (lf 3195163) (lf 1008908578629353530))) (node (node (node (lf 1006739467) (lf 1144034160576168026) (lf 1006739467) (lf 1006739467)) (lf 94905178124558541550600218) (lf 108203214782563297027211302) (lf 9060614188)) (node (node (lf 14429642899) (lf 1022424877887946778) (lf 14429642899) (lf 14429642899)) (lf 127008023109831) (lf 2007267) (lf 1008908577555300396)) (node (node (lf 104464343285902) (lf 5903597691702104670220) (lf 104464343285902) (lf 104464343285902)) (lf 1071971074416623758) (lf 1153060609606910140) (lf 123152819290158)) (node (node (lf 385069) (lf 972868785286086694) (lf 385069) (lf 385069)) (lf 6376087579) (lf 3522871) (lf 8486484170782192386124))) (node (node (node (lf 9961448974183116652550) (lf 1022407284762116108) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 8389107765) (lf 811051) (lf 112155823800327)) (node (node (lf 12416393367) (lf 1022418281489170468) (lf 12416393367) (lf 12416393367)) (lf 14027399367) (lf 2007221) (lf 123151745450028)) (node (node (lf 1351717) (lf 8560009904213916385294) (lf 1351717) (lf 1351717)) (lf 123709085573265) (lf 17249067233) (lf 8265123228703135580212)) (node (node (lf 12550856883) (lf 140751447769168) (lf 12550856883) (lf 12550856883)) (lf 8389402701) (lf 3342673) (lf 8265105228598277226574)))) (node (node (node (node (lf 1155205) (lf 119854284357716) (lf 1155205) (lf 1155205)) (lf 1499191) (lf 6510288929) (lf 3457387)) (node (node (lf 14026940557) (lf 1022435872199081998) (lf 14026940557) (lf 14026940557)) (lf 516129) (lf 7315693613) (lf 1135030260460388448)) (node (node (lf 14698373275) (lf 1022425979681292348) (lf 14698373275) (lf 14698373275)) (lf 1679437) (lf 17249001689) (lf 98963563118638)) (node (node (lf 335911) (lf 7674539171474529533974) (lf 335911) (lf 335911)) (lf 5704818709) (lf 3260687) (lf 927843785336537146))) (node (node (node (lf 1253511) (lf 1135024762163953750) (lf 1253511) (lf 1253511)) (lf 3825655833) (lf 1859747) (lf 3359103)) (node (node (lf 10182836929063844724740) (lf 1022408384944848918) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 918844288368394372) (lf 17114718439) (lf 927840484519739436)) (node (node (lf 10805797007) (lf 1022435875957178438) (lf 10805797007) (lf 10805797007)) (lf 44535523106831) (lf 1007675) (lf 119852807913518)) (node (node (lf 3959808043) (lf 855771896439357472) (lf 3959808043) (lf 3959808043)) (lf 1108003719927611542) (lf 3244321) (lf 1144016568390123578))) (node (node (node (lf 10403029131) (lf 1135030259722092640) (lf 10403029131) (lf 10403029131)) (lf 103916399648923) (lf 9076870067985174806694) (lf 98961684070407)) (node (node (lf 1677910037) (lf 1022407286104293408) (lf 1677910037) (lf 1677910037)) (lf 1646665) (lf 2023635) (lf 963882476215304236)) (node (node (lf 1297089471455625232) (lf 1153009474932572172) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 62127843434573) (lf 14093884496544902529086) (lf 138546787516462)) (node (node (lf 368657) (lf 7674728341350577111096) (lf 368657) (lf 368657)) (lf 137453652033690) (lf 3440955) (lf 8486511192379956658252))) (node (node (node (lf 13892706443) (lf 1022425976460066828) (lf 13892706443) (lf 13892706443)) (lf 16980091061) (lf 1941731) (lf 112159246647372)) (node (node (lf 12416458905) (lf 1022431475628900388) (lf 12416458905) (lf 12416458905)) (lf 14564270277) (lf 8523800679) (lf 981902372551442476)) (node (node (lf 125906229436579) (lf 7674674275065304383502) (lf 125906229436579) (lf 125906229436579)) (lf 941365585509941392) (lf 3416479) (lf 1026919678603984948)) (node (lf 12550824083) (lf 53332690034767) (lf 3277145) (lf 8412697195586731589710))))) (node (node (node (node (node (lf 1335429) (lf 1008919573745631310) (lf 1335429) (lf 1335429)) (lf 31339638464533) (lf 52232909938767) (lf 3318163)) (node (node (lf 139279) (lf 1022398488803180558) (lf 139279) (lf 139279)) (lf 8523341883) (lf 2056431) (lf 1135020364855738446)) (node (node (lf 1270064576834265098) (lf 1022425978204897318) (lf 1270064576834265098) (lf 1270064576834265098)) (lf 5302231115) (lf 7986667575) (lf 1135026961187029036)) (node (node (lf 1026919682161262724) (lf 7674521155976508391444) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 5839167571) (lf 3227913) (lf 1035927976699134006))) (node (node (node (lf 188423) (lf 1135030259721961556) (lf 188423) (lf 188423)) (lf 105015777091735) (lf 141302345441441) (lf 3391859)) (node (node (lf 1812111379) (lf 1022405086275698708) (lf 1812111379) (lf 1812111379)) (lf 13356277955) (lf 15906676941) (lf 98959536537644)) (node (node (lf 12684845205) (lf 1022424880303865918) (lf 12684845205) (lf 12684845205)) (lf 5167947789) (lf 17248887001) (lf 102260219002926)) (node (node (lf 466985) (lf 7674728322658879438870) (lf 466985) (lf 466985)) (lf 52232641372183) (lf 3293461) (lf 8265105217603160948794))) (node (node (node (lf 1384593) (lf 9298167939321234718810) (lf 1384593) (lf 1384593)) (lf 12416622745) (lf 130307497435301) (lf 3539327)) (node (node (lf 810731505810817156) (lf 1022435872735952918) (lf 810731505810817156) (lf 810731505810817156)) (lf 1630279) (lf 974965) (lf 1135006070465789996)) (node (node (lf 10403111055) (lf 124808529166416) (lf 10403111055) (lf 10403111055)) (lf 114912858300559) (lf 2072701) (lf 139646433132590)) (node (node (lf 3020201997) (lf 8560226086891635212320) (lf 3020201997) (lf 3020201997)) (lf 12691792317210438467608) (lf 3408175) (lf 981896874993287244))) (node (node (node (lf 9887797105876965343236) (lf 1144040757645934694) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 4094124085) (lf 15638241449) (lf 927843786880041018)) (node (node (lf 3825410069) (lf 1022425977802244128) (lf 3825410069) (lf 3825410069)) (lf 5436416069) (lf 9224480056518695862450) (lf 113255335444524)) (node (node (lf 11208532131) (lf 882782499087351820) (lf 11208532131) (lf 11208532131)) (lf 62128917192721) (lf 141304358887615) (lf 8265060178308352278580)) (node (node (lf 3691421747) (lf 140749837156408) (lf 3691421747) (lf 3691421747)) (lf 6510305357) (lf 3227973) (lf 1135019264605814860)))) (node (node (node (node (lf 1597587) (lf 9298194954321929224270) (lf 1597587) (lf 1597587)) (lf 103916265447589) (lf 12913288357932669026382) (lf 3408231)) (node (node (lf 5435957261) (lf 1022407284896333838) (lf 5435957261) (lf 5435957261)) (lf 69823216705591) (lf 1859755) (lf 125351037140999)) (node (node (lf 1794203) (lf 1022431476971077688) (lf 1794203) (lf 1794203)) (lf 14698520779) (lf 2023607) (lf 1135030259721961516)) (node (node (lf 819747502366670982) (lf 8560009907512451268628) (lf 819747502366670982) (lf 819747502366670982)) (lf 14430134467) (lf 3195149) (lf 1008906379606097974))) (node (node (node (lf 1237127) (lf 139646433362004) (lf 1237127) (lf 1237127)) (lf 100617327796375) (lf 140752589619360) (lf 3252619)) (node (node (lf 12013707411) (lf 1022421578950361108) (lf 12013707411) (lf 12013707411)) (lf 14161600707) (lf 7584210991) (lf 119852807602220)) (node (node (lf 12684894349) (lf 1022425980218163268) (lf 12684894349) (lf 12684894349)) (lf 936861435992506508) (lf 1153056760913527000) (lf 963882476215304238)) (node (node (lf 12416524455) (lf 936833391197290522) (lf 12416524455) (lf 12416524455)) (lf 119311441649815) (lf 3227927) (lf 981886980865081402))) (node (node (node (lf 1646761) (lf 1035947768579670106) (lf 1646761) (lf 1646761)) (lf 32439015923739) (lf 57731273252903) (lf 98965106622508)) (node (node (lf 14429659287) (lf 1022418280818081818) (lf 14429659287) (lf 14429659287)) (lf 98531217785703672605851654) (lf 811059) (lf 927843783054671916)) (node (node (lf 87971266216078) (lf 1044959922616074328) (lf 87971266216078) (lf 87971266216078)) (lf 936862535504150670) (lf 1153060609606975724) (lf 119854284357678)) (node (node (lf 3154436111) (lf 7674674288259443916838) (lf 3154436111) (lf 3154436111)) (lf 14564384921) (lf 3473717) (lf 112157702914124))) (node (node (node (lf 13758505101) (lf 1022399588180606988) (lf 13758505101) (lf 13758505101)) (lf 68723570860085) (lf 892971) (lf 1008908580172857402)) (node (node (lf 5973155865) (lf 1044959918857977888) (lf 5973155865) (lf 5973155865)) (lf 7047094345) (lf 7852433461) (lf 1035941170838618156)) (node (node (lf 12013854883) (lf 140746884366348) (lf 12013854883) (lf 12013854883)) (lf 123709085573325) (lf 1148555360443678910) (lf 927840486801653812)) (node (node (lf 12550840499) (lf 1153035866970128452) (lf 12550840499) (lf 12550840499)) (lf 8389353549) (lf 3178833) (lf 113257214541902)))) (node (node (node (node (lf 172037) (lf 117655261069396) (lf 172037) (lf 172037)) (lf 9002857885867424759956) (lf 53332690018385) (lf 3309929)) (node (node (lf 9731956877) (lf 1022424877082640398) (lf 9731956877) (lf 9731956877)) (lf 17114325175) (lf 7584194661) (lf 1008926172358901850)) (node (node (lf 14698111123) (lf 140752723574840) (lf 14698111123) (lf 14698111123)) (lf 13893197963) (lf 16577781975) (lf 138546787516460)) (node (node (lf 1035927981061849222) (lf 7969840197942238478356) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 5973385285) (lf 3162383) (lf 9371864826031473524794))) (node (node (node (lf 598033) (lf 1008923971792142422) (lf 598033) (lf 598033)) (lf 1515577) (lf 1876195) (lf 3375485)) (node (node (lf 14161207443) (lf 124804502634516) (lf 14161207443) (lf 14161207443)) (lf 97926090784102505085681668) (lf 8523735119) (lf 139646432821292)) (node (node (lf 103364831690892) (lf 1044959921273897028) (lf 103364831690892) (lf 103364831690892)) (lf 1062963875027648652) (lf 1024123) (lf 1035941170838618158)) (node (node (lf 15637881001) (lf 828750298675085344) (lf 15637881001) (lf 15637881001)) (lf 1108004270019068054) (lf 3277083) (lf 9371954898024021098554))) (node (node (node (lf 1812045835) (lf 1026943867859796064) (lf 1812045835) (lf 1812045835)) (lf 105016045559987) (lf 9076870068535266394310) (lf 102263507337262)) (node (node (lf 118209782145171) (lf 1022425977399590938) (lf 118209782145171) (lf 118209782145171)) (lf 8486430125394151096454) (lf 2007251) (lf 102262098051116)) (node (node (lf 104463940632718) (lf 7674521151578461880332) (lf 104463940632718) (lf 104463940632718)) (lf 1071970524325265550) (lf 1139548161054703804) (lf 1135030259721961518)) (node (node (lf 7583686701) (lf 7674701319752812838968) (lf 7583686701) (lf 7583686701)) (lf 6107521051) (lf 3227961) (lf 981896876469731404))) (node (node (node (lf 9961593089371192508422) (lf 1022408384273760268) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 8389107757) (lf 614443) (lf 112159246417996)) (node (node (lf 14563877015) (lf 1022420480512458788) (lf 14563877015) (lf 14563877015)) (lf 14564270279) (lf 16980549861) (lf 7516880940)) (node (node (lf 55528894341157) (lf 1153009475066789902) (lf 55528894341157) (lf 55528894341157)) (lf 123709085556937) (lf 17249050849) (lf 981883682330198068)) (node (lf 12282388643) (lf 8389304397) (lf 3424599) (lf 963883577471844430)))) (node (node (node (node (lf 1220741) (lf 1135026961187029076) (lf 1220741) (lf 1220741)) (lf 31339772698647) (lf 6510223393) (lf 3285391)) (node (node (lf 14027071633) (lf 124804099981326) (lf 14027071633) (lf 14027071633)) (lf 499769) (lf 8389501005) (lf 138546787516421)) (node (node (lf 10805797013) (lf 1022435875286089788) (lf 10805797013) (lf 10805797013)) (lf 5436448843) (lf 16577798361) (lf 837769590141796398)) (node (node (lf 7046766631) (lf 6789122477532624715798) (lf 7046766631) (lf 7046766631)) (lf 1761367) (lf 3178773) (lf 1035930175722389562))) (node (node (node (lf 1384583) (lf 1144031961552912470) (lf 1384583) (lf 1384583)) (lf 3825639449) (lf 57731139018789) (lf 3383707)) (node (node (lf 10182981044251920580612) (lf 1022420479572934678) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 8412634141899923931268) (lf 16040911055) (lf 98961684070444)) (node (node (lf 12819112091) (lf 124807858077766) (lf 12819112091) (lf 12819112091)) (lf 52232238784527) (lf 2072827) (lf 123151745450030)) (node (node (lf 12550758563) (lf 8560145022098342395936) (lf 12550758563) (lf 12550758563)) (lf 1777753) (lf 3277089) (lf 8043708269816829296716))) (node (node (node (lf 10403045515) (lf 1144037459111051360) (lf 10403045515) (lf 10403045515)) (lf 9224227824150620029082) (lf 1908841) (lf 1008905281637974068)) (node (node (lf 2214797335) (lf 1022408385615937568) (lf 2214797335) (lf 2214797335)) (lf 4899528773) (lf 2056419) (lf 981896874993221676)) (node (node (lf 1319065) (lf 7305739392490930634764) (lf 1319065) (lf 1319065)) (lf 62128917192783) (lf 14093884496544902398014) (lf 139646433361966)) (node (node (lf 925741) (lf 7674737348549831868472) (lf 925741) (lf 925741)) (lf 137453651968154) (lf 3473723) (lf 1008918474234003532))) (node (node (node (lf 927820697673220230) (lf 1022431474018287628) (lf 927820697673220230) (lf 927820697673220230)) (lf 138551150198964) (lf 2056429) (lf 1135019265344110668)) (node (node (lf 14563942553) (lf 1022435873675477028) (lf 14563942553) (lf 14563942553)) (lf 15638012101) (lf 8523800663) (lf 1008923970718318636)) (node (node (lf 125906229469349) (lf 1153022669206519822) (lf 125906229469349) (lf 125906229469349)) (lf 1008921229322190992) (lf 3482023) (lf 1135006070466281524)) (node (lf 6863008549520194945170) (lf 69825498701915) (lf 3342681) (lf 8486484171881704013902))))))
set_option maxRecDepth 524288 in
private def p15561 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2fe00b80be859f00ac16742cd80560b322afc5390abd164e30f85928b3b187c2ce45e78c3e17aa2f2c62f0bcd168e31785a28bab17942ea44798c4611e22e6c6310b99178e2f185e88bff178c2ff45f58bc617d22f6c5e30bd9181e30386168b93181c2e445c58c0e1712301c6350c0516d631a85b489a318b4268458d8c56134201cc58d0071162e2c580388b0b161401c45838b0600e251ec6470a75158e29c8a3c84a314f412842538a7a094a29dc5390ac50f6629d83d8855b00cc1564a418a82290252dc1ad031d186621b86189447007c5114a1f8066287a2adc4b70ab50f8e2a183e28163150c0584a19835a28620c8c0310321064e0188192832f00c40cb42d980660b6216dc03305b50b5e01982d68ad715042b5456d8a8215b22b4c5410ad115be2a0856e93ef15044fb4195806206520c1c02103050f7e2a183de87bb150c1ee42638a8a098a1edc54307b50f862a183e08aa714fc2a94173887a05ca158c43b056101fe016807e88bb10e422e40db805e036a038c01d00e1031e00f80c6889710dc225444d886e113222dc43908b5116621c845888af10e422b4181804206020c2c0210309061e0108186857f008c15f42bd80460af2161c02305850b0601182c0858b008c162425f8a8a097a130c54504c1155e29f85568aab14fc2aa45518a7e15422a7c53f0a9d1ec629b87b09487150c5214a2d806228b24fdc02313f51ad652d81db03be1ad252dc75d03aa1c5a157c2d908760abc2734a5989ce02e41a24a57891e07040df84e714a70e3c1c88012868b123c1a2481f81d2006c40f4345891a018451442ad868a0ab416b4a4989aa136c29747b18a7614f43d843bb83ea0a4c1dd49e780660ed24e5c9e70546272a522c0d10bb128ce006831714ad27fe18b807d00c117661e783b48b9700bc018823488a710d425a85050312114a220c5370bb108de219860b0b961104105845f046e14c22a4c5370a9118fe0de8a448bb3152431f85d88caf0a2c1438656921314dc5198548903f0e6c40f460d83fe139a2e7c60d0c46173a41cc1bb04d2291241ac9ff09a120c60cd8908900b201401c482780722014035457b804a15ea228c4b108a1161e3178587007118e652480388c6703d402845f98bf216ae31985aa8c4f18e431384d08d030cf41d286808b13162401c45af82ba294c2d7481f901202fc40cc5fb0b4318d42d0480985d20f22402ca510b091fee1f487fa8fa720641fb87d28ff70fbc1f687c88ff3029406647f58fea0fec1fe83ff0ff11fd63fa8809080e20e23fac40908161fd23f0c7fb081a20c23ecc835080220123e8c403080a1fca2c7c58f0fa21f841f588268fa30f941f387d08b1f211c3ec83f1103d0416082858e94af0b641ab45d38c62174a52ac4ed0c5318c431484d08b2f18cc2cb4a538c5e16f22f8c5f114a318d42c74a4f87ca1a4a526c3010a5d292e04f80508b13162405f861f0b4929262c3862f0be5170e31785c2948f026c0284a25837609c412a45f78c6217da2f0c5e50bc1184e31186128c7b14f41478a248bb318f42ec855d8a7215742668250948b14f41418a24859710d41654a43891a13841f04a2186160cb20fec545072609841ca81fb03fa28aa30eca2100710e4e2a28493037e07041c945d78c5e175a23cc61d08f129062898568947f151408a83df07ba124c2728262846307d41184a3b821a28ea2b0c5390ac128f625b856087530f041d44a3b8a8a07d4149825e9473151414a856e946f151408e83e28777146c06c8234876b0eec26e83b4946b0c5c189801294670d04518c53909fa12c42ae4455886a1152517c439097e0b5428b845c8c3306c40d6844a8b03160430c8478945b10e421e81908bb715142ed46018c721802515c31b0632004a308c6110c8528a621d843d0025156e27f840d0ab515ee2bd859700ed18864fc86208bb709ec2ab45c7895615fe29c855c8afb10dc27b84a5089508c628d80d904610d0631f863c83a710d42ed85df0afa15fc2e3860f0c3a074c22a834108f1289e14f82228c2318c4308461b8c3611e2165c2cb08a928960f582508ab714e42ad463f8c7e18da511c0ab018d063e018818e9443187c2c44a1f854e0b5a50ec021035a059c0c241078b42041631a85ba81630e341ee4001820e000408240af816202bc2734a1b834e06a44dc4a1982ce060a50bc4f5042d28561858494942700c40d78050942300cc17c8050941f092410dc4f50435282e095812f0435170631a85c0940306b40188167032518960b1842e88df18dc2c085d90c4a094423a84d088d711ac23784d104a227fe31486310bb9046e02283d2822f045c08d801286ff18fc2ec437986f201241bf482985a2004a221c43309da127422147e581b20eda38ac7e50e29112621b8448901b146c27347e5901a21943f289ff109d1f9629f810f07be0c3c3f283f1105120362508867101a160431b853904ee282c2a4480d90ce18f450083ff080a100c427880d140e20ea500c8670a7228042b0828b0eb5283617e852e8c1327e43044a0b89d220a2504c2bb0025281e2a1838d062a0f6a502c641140718e42ed444382ee110a500c4b90eb527fe1f2882887c70e341f149fd88f2190430dc6390c3527ee15382f309e60b024fcc63f0c790e561f084e504c10e4e1f08393072a004a4fbc5150add) (q (ReplayFast.packedGroup 6 0x11722e8c6270ba2088a58dc2bd16360b02595c02701c6161a53dc18114f6060a03cc00300f1181e05380e90c0d030e10380c2820f0e740834b29839e2c22593c50d07792c9604d807e8c3318640c84a4b83e2004a079c0f31495044e0898111822228a2591c43b0872138426d83b316430bd416b4acf894a2b3a58fc6470ac129be5378332819702940654aa781ba2a9a58aca5116292c7602a808300cd2c6e253844a96330bdc0284b1780b2125254fc61d0bfa0f1a2fdc61d0b7e05721e2c3c5153e17ea302c2ff05810be617c82d888270a9c17982bc881f022419f841307aa01dc302840e962b015c0334b138a261f1a2d7c0df0b5e0332550c1b700a1032e06e8aa101952c462408356961f020c03b45158a2a15aa2b6c4c10ad92c360b581fe96170b8419d836886f70c0404f837a94c300ac1528a608ff70cfc03b444585fe11122c4c1ad1589125619e80768697005c2c44347868e0d2c24a47d38602108c1c147c7898215ba2c7c7fb0b1e1f4c1f983f50f8d1fee3fd858e9033029c15bc39d056d0f0e0538207017902fe05380e9073202fc40c83c28237012408d45c581ba1712083c15d020e02fa584c05900e9208621f882092170a84151890a960f017c5144b0584862b52581c02f01662c060858a288407080c47a890b041222aa57fc08511352bf626188e895f7229c07488ea95e30374065c0a5019508d626d84e3028a050411a483195e224dc1738948833f067c418890095f308245464af781da039445a41938452064a57ac08b15e7015c03248f3812a021c44d420391e622b410188a891e7081410388f6833f06940cf88f295e30bbc17589308427084c56a4891805200944484aef80b601fa576c5b101992bae053881e8fd70cec1d087ea8bf3038c1d180cd0bf20f0a082c065020a057231cc33b0c712b5621b843d15a92ba621f88e495cf00ac01388c295cb136c27083b68ee30e743b84add95c62b744754ae3883e10744a24185886e10f40da818495c323941cd88ea95bf10dc21d82c0843f087c45d4add883623a22f1c0390bc60ae256dc2fb013a0cac1c14ad9886e10e4020803f08d12b5e1518914949b136c26a830314992b560d981848fc315643fa87e095a7238446e8207114d245e47882a3122d232649f894d074a2322568c437087201340258468959f13dc2ab49f7898227da3d3c40907fe1e9a566c7a508061eaa565c16f03fd2b2615382c092ff0a8c4bf4ac7835e064a511c0f114452b160b38180958700bc0168156861f0c3c1ef4ac18a0215fa2dbc59d0b6d2afe2608a38957b26ec14d89b4946f0b5428b83b2823b28dc08e849304c52aee2f086470afd11ce2bf847304a1163623c858c941b0b1417f8a0c95730a1c0dd8a92956f06ec1284a2186de2882383c0fb07a51bd638a88588de71bd438386f307d21be2383c3e507e61c1a37ac6f50e060fb438740b786f20e0c04d8356816b02d405b851f8a46147c2734179840e05e22d4c0db066f02dc05a84e6865f0cdc240832e837f07ec0df8260856f0b7c15280bf0b520ada50ac2c1057a129c50a45c98906124c199435586060e0a1a7c34f06a9162e25e856e83c7162c2e481e2956b02741c04ab3809e012c1e94ab1821e0f72557c47b09120cca2d4c5e30b512ab6244847b06692aae0278047070115ee02c857a955313e42ab4843812e210a553c0a5017d2a960b58184954713cc2254445888a0b02302c59d0c092a862d68a9f8b4202fa2e2c0a5017e167c2d585ea8b4f17142d34a9980aa2a6254eca510b312a6e15383bc953301dc2cc8a5100cd15764fc837f0ab92a5e29e8a9508f2177c322855c952b132c2678a938afe20a650282508c23294c30883b301aa20a23b1c1b30305082e0f3823904151b1e3b182690d8d1b6613982670db1210e02d80709047210c41183e91035210e1f983ed10852a4602c8076951f0bb44a44607873202fa231c58b0c0e118a308ca53076d114627e8a310c22114230fc2f30c3d2a360b28178951709dc13582750d712a2625f818d08b92a1e0f38a74950b12fc28b82d508ad1336266853a950713c42994a8183da090c10a4a7f811601aa53ec177041529de24f8a7686b71da41ad876e94d712fc5354a7b89f6112222dc4f308b529e602d801290771414283883a94ef12843714a75886a141431443a9870e0ea2129c1eb04a529ce0d7819494e316842c24a6f894e0b020fec11503f918e631c836a94db0c3c1ed445b8a16116a535c2d5069929a615582bc94cf144425e856894c7128413b854888b711940c7c45708b611ec30c8a63031d0d061a0854894cb05ac0c04a6382ce112a530c2b70bc600e252fc4a509ee153a413c4a5104d29762788630946706dc2344a2584f20982413c4f708911fe6240854e8fcb0dbc185834c8c6b130452046318952153a317c4f10a6118b61c683da8c571424311c4c10ad10d3e244834e8c3f0a9c16c423789da08da0e9c4bb03a511b600a882680130024519446b88da11aa1cac5450729185e28d87e48bd7009c3fc4451886a11422f4c53d1449095629e8254817b005c05e4179803205e215bc01b056d01a600a806880cb00540324067802a019a035c01500d5033601380cc8197009c06540c1802e030203ac02500e901e6012807880ef009403b40c3802e030a15cc01b0571) (ReplayFast.packedGroup 6 0x1c66020803d07a51b5e33683ed0cd1185633683e50cd1183e13d8ace8bdb00bc01983bc8bab1d7c0ea87188ba31cac0ea86d6857b13cc23282bc8a0f0c9419f81a2859700cc58c428383d60a0c28381890596183c30a8a030baa289c31f42cf850e298203cc0390b0e17b42cd8079059d08e60f384ef04721742281c2f505b10b2e28182ca863713d42a1848d06362ce20fec54303fa0f820f9c4f50a860e3428981f307c51e161c384ff08e91d660c68b2c84471414111445d94c2281422443378872145c16a84bf094e139c22e80d9066e2b2a2bfc06d066911060dd8271050e11042bf84c9105115fe2bf84c7088112ce0da8182859712cc165473b80ba004a30cc6370a9114460868a24897b1fd43ec42bd8a2212f416282bd08b1059e0b386188c8b265c1ce89e888030fec2008784897714f425d462785121d62266c26b0f3111e6168834c860f129c16a8a6b14ee035c51a42518a7212dc18384790bbe191426682508ac312ac2b0456b852a15aa257c1eb0c4d12b625684af0e751886310857e8f6713041a647ad869a1e7e17b82d88f2b0c0c55047658f3e1ee43d687b30eca2bbc3ca47658f5a1ecc3dc857710721d9241fc57714bd20e622587b8900b14242b886228f5b1eb41f8879e8f5b1e543cf83e5162e1eb23dcc8050f71145614b8514900b1e7c40283ed0f5920163cf8b1707ee1e523b2c3eb0f5905b60b682328c7b14242b7407580aa01d21c9c4f10a9d030607480a7018104561c981148afb201457a4573814a0d2a26cc57d0b121162224c4ff089104462478110872b15cc31e411584f6045413084d90eca0e523fcc0e50695088e0f582230c7d18f63fc854f0c7a134c24485688ff311ec240856909ba0f6a3bec3ed07ee1f5a225c10f08950b1628882c4808b013402242bd943e0af227cc27d09f11d962408556808b01141be453b837a0942253c517094d13ee40e83ff1049131625584c489f313e42a9449d893a1df21b1c3630ec9030653880c0894f0b541de444b87ba0f7c26b87f8889312dc206853a8577129c27d84490576112c0be844d14a6292c062810901aa02e2078c06d06220cca06dc0f101b5063e28b818e8c7b18f42a747bd88f62abc19a82fb07010ac616882b0831f1124209818e8c7b135c1ed45d3837618f2111c1890bba174c1114315821e0c5225dc1bd09751db601082328ecf12a42ab46b7852212e40de8a928b1b14e421a84b10b1916063b686b6897712ec183858086bb0d743b341f9810e2ca20fbc1f703f11ede08780b08edb043c3b647938c5a122452047818bd2290412d876d89120f8a1aec77906ba1db23bdc51309cd1d6625b83408e37128c38d4729841a139a30dca03099e186a38dc4b7060e2a5a387c37f14c11ade289856e89a30a2c26846a58a8a1c340ea875488eb14e423a45cd8a7a280c2e644d1897215fa239c5dd08e511d623884d10c521784239c64308e511c623a84708c7718ec3db828b0e5109ce352877b04e61c3a352c27504ee1b0a1a0c4a104ee0d02351c2ff15bd01a602a808300d118ee14382850eb117a6289856a872704541c945cd899e189a2a2c1df03b61ac2162c4bd08ad046617e82c48223136c0fa8293155204642e581108a6f146c2a242f38b4617ca0bac71b09d21adc2ba81750f7a0bcc29b85cc86ef0ccc1bb83348a6f1c64531863706fe2cec38c88390bd111be1358537050607ac283846b08de15222e6c3f70fd107ce0f981fd891a139a0bac2f30aea1adc38d86a30d4a13a429b81fd022a099413c839301621c643c0883f14c60e1c31d8aa902e90bce35b871b0aea0fb442a420b86de10b20bac5cd0f26079c1058a7502ea05dc43382f310c52cee142875e83df143427a81ef0a8a28920f9c1f103e51ade0ed81df0aea1ada59cca4b09cd133e23a84cf04a128960f78a248af715ec2f74a3f852628fa59bc1df0dc92cd6018803308b92cce38e81d50d892cc638281d50e9d17c62f883688c3f187c1a64acf822a2b3a41cc101061d0c5618a83de8c1b003c008860c906b14f40f588390a0e20d2540c4f5150107e60fc8012965f12a45464b17821e0c3a063c0ad018d0dde1bb82c095f30c2c199471b8aea1c6a567c3dd07be13942498260889b13ec226471b8aee1c6a566c47b09120cb2504c2fd0581113625384491412112a179c4f308ca116c15ec44b089a0bcc15384a705792b065668ac10e3103ee07d80c690d312241f0471b90d2077c38d4acd83be07543af4ac183b61ada55bc27b159d28260be8a08955307d41498262952b0a245544a2b80f60d3a0f9c4e503e628ac1f04a6d871a29b21a0c3410afd29860f4826d156d27f629c89fc820f039408343c581d20f1252bc2df14c115162a28a56855f00cc157463d8a0218f22d7c0a90b5d103e02c840e8f4f1e9c566447188e22a52554c4ab1581030e07380c281e700bc07943c381ce0f0a54cc089162d125604484948ff702243fd419b83362be20d1c083153105e60d18178951b09f4554437b884a0dea544c19b151929de28c8a888933126453b45eb81ba17aa577c57714b92b261798ac89577025c57749f7852e27da52dc2fd15bd162e288858a855b0bd41564a1f82ce296a50cc2f3143d00860108a188c7b0a3c55d863c93fb10d44fe8a30949707cc525415f82c2057c0284b2d8a32))) (q (q (ReplayFast.packedGroup 6 0x712103c82310b620ac1f28850838b04ac0968335038908160168a7883f30c041e94063926a018c46a83d5091a13841ed8021116210dc23e843d09aa07e45468557030e04b447c88e5082a08120fcc48d08fa07e419a84e107b6163a102c8410eea05dc38141f9926a018c46a83d5091a13841ed80211162123c271847d09aa04ac09888e5123609842ab84150f5609ac4234063804222c4031812510f5018e01088b1091a13841ed847d09aa018c19a8127038b155c2c741ab805a02b207ac39f074203ce49780bb887210ec2814057887a10ec00e873a804303cc48680e70176138c26a80f511aa029c02b8201043202f42cf85970356225c21b81f9004224120d5c0f3121a0a8c14d88e5028a249a02bc0f3121a015c15188e480af078c47c80f511aa029c079890d01ce06ac05e85a50b26071443d81c700ad0716079890d025e07120f1c437087a061a0e2c29f1235015e02b808d00c906ae079890d086e10f4103818711f103d6079890d0356239407a82050246246a07ac0f301761234271847d087a10ec26a81c510f6078c47c821901ea246c0e5864f0c9a045c19a86c10d7e0fac35d41e3886e10f40c380f309c602ec26a821701eb06ac07a41c58356048447241ab81e60a8c486419b886e10e40cc81ab126e0c0c23440f3927203cc472809101ca066c00b8529126e06a40e288c115ea18742fe852b12660e6420e83c8838b2bc42d08aa707322c3a079c0f303c61234270847d09aa048c09083350aae0f6c2c78429127103d609188e481e72bc452888d501e621ec046876315e503ce46a80a70336078c57885a101e6239407280bd04022b5447c80f504be0694433893681eb078c21c843b05ba00dc07a852d126e2bd417282d9125e16c416b859d06720d24548889681eb027400e893313e62aa4171893701ea24bc0db8a10833700a457e89e9120903ce0798ae1014e2bc42d080bd0402082456a88f881e703f40f1809d003a2bc42e080e901ba24cc4608301142603cc48281b311f204bc48d81c50335097e00b88e501ca02442c385bd126a057420c8ae883c702ec00b84e109c610f421d8b11120a00a456b819d0c0e2394072829d124e078c0e78897005a2c2412f801d00b62a3c009425f9612181c5888905033a00a4176801710f61d8c12f4b099622241400b802915ae067430388e501ca0a7449381e3039e052c44b4ae9926614ac49c41e392622ba417685870b36078c1508763123621ec246847d065a04a442188d51612225a574cb191271181e5788ad70b422944246847d165a21ec09088d50c2e0cb4521860715d2163a596c0630ec6218c0354763886e10f40e3876295af24c4044808f112e2b5c43d4b11835e28b2578c5ad16222bc44f44b11962223042d685eb160e24d216cc8c1087210ec16e8aa90a5a24dc172892f05b22ca61cf85ea95530b7426d84e309be10e426a893305c62b9455442ed85da24c203ac08300e90bb617688310a5a24ca593c5710b1d2c662618529126d2c4649c8905033a00a400b8529126e2bd458885850122021c4728141112d2c460748b0f8a5624ca3b1c76311f12c1e1cf843908760e8c1d389330f3e24ba578c229043a2bc44604afd8052009c482822911812bd616e89f305ca19cc4974ae99266109c49c4ae1825e246a56bc48d08fa0cb44214acb80aa10e421d87fb161e24c419c8343164224ba554c2af125d2a8605188d5014e02a445888c1003e2a5e01783448e3f0a2438f463980560b7c04a83210c712a4e15188aa843f087c47040ad803e10f421d805f015a004a547c14d0171087e10f88de809b0134027824894ef10dc21d8b2f058529c653888e685e329dc17882ef128929de547894e94e3237c22788ee94c70c741614a4780822b7a513c43d086e060a502c20f15a927d61cb839d116927ce17582f11265101e07c840693d310e421e8ac6932f10dc21e8762921721ec440839b10d9240e57088a6919f254c49c843f1205199e33388ee8cd7123c271866a90cf10dc21c83031465218e43d8325126120e60e288e2905321cc0e388dc901b233c15188ca86570cac15f46d7883e24ea339c43908760ebc16c466f8226098a336c2fb15bd19ae08982608ccf2ba446e457f891a11f42bf457d887a10ec2be466588fa13542a7461788fa135409785568bab17540ef87108c2b240c0e38884827f136c27084e309be13540a1813f14b10126024804708d115f608b8a428a6f2b5c47745259216238c14f88e08a372bf4477449383b61d1a1ddc48d086e11f421d82fb05270ccc161425f91ca21ec46a808b01ca15f2118c0b3160d07d625f82d5165906461808380823b0c045234005800a0a4c11881f50a36172c08682630a6e135c2928616800f1bec0ef882e800b043400e800700460eec1498231035e07d408e80d904be098c0c884830926001413d8043866a163a002c151008600140ab807f05aa29ac21283b4880f084412441f783ee20321cac6650c2a19bc01d8033005a01041e58aef0aee19ac36b866706fa20a420684070ce60e5433646d78aee13c42a7867188f62c42332c6650ce22c5c36b466986de0d3a332c6710cca0fdc334482993ea27cc19e89808c2b104401e804107a620a45368614905319941f886688fb300cc017838d164d1ee6289838d0bd91d7e260830b06ad) (ReplayFast.packedGroup 6 0x49446640ad803e008404980010326289c1788ae31142253c480802501da00640ae85bd015a161a079c02b0052241a02ac6e103be1f7a010c00101e6008402a419b908a0fb442e405580aa00020c9c04f15bd04e601580f311310416075891081d3006400a88748167009400f8001087205742dc85bf0b2e2a4419c8a19015a187400c88fd153223ea056c199145a067a049c09315fd01b600b801911510086242848d069a2aea00fc00101d2008400f40558cda0152010cadf004204ac1dd402180462b7c11483ba803f03a4010801f0002064c082888709b613840368429084e226c079889d0cd2227c1d980b3113101b60c9819b086e2b24523802309b6121424684e1091e138c26f84d500e6222c036812f027e29641a2889504c60354069889f0ade0d5c1ea8ac10f4e1f840e4828f08021fca036c88b113204140118485091a138424784e31126098409c80ad00da226c1a88a290172050c44a889f04960f5419d87988337123427083da832719b410b40e9803e000421b843b111a181433688ef033623740d28019005a008c21c843d11d20bbc0748a5b11d6146c12080950462170c59588bb015628a402d8829049a06bc0c9424d91be2a241008a22846302542f98a5b11d610dc21d841b14c60db2074c8e904be21cc04788a711de0bbc0cd88dd034a006401680230a3620a432980e9046222ec06e84370876298c23640e98ca621cc45388cb15e616442c380e90499097e016843b087a008c02d801309c2138c55d825f00e602e212fc485091a10e406a861e849b296c475424189b613541df85348337265c0cd4229887a10ec016805b045100860008a5b004108a6009806589c2138c0a0813d0171008600086a31491007e010800115be0bec21c83391432007c03241c9867210143f0405990fa0d0c4414021800210dc01080591592239a02cc0010cda0162039c1091601016600084370876181402c8073090a123424784e3086e10e4079835112820154082831d024204bc30b88d7123a098411481c9101e1d9413886ee8453202c37682710f350726177808908c215ec1b54059886e2b2449d40218002008402c866d0392085e095805483931a8c336894905ca1234163848500e60d440e48929129210dc21c81d10e6a1cdc2308738839322cc4a4802500e623cc0d48a5b128a0e6406181431189066e52d810389b6135429a40c381ba15ca033c4db086e10e426a8429084a28cc29940598cda23a202bc22913d10086163835905c20224012800108fa01640108055024204ac452810501e22b7c0118437087a10ec020804f05fe0bf4009818311b6236405188cd01d20e640d2834a80ab123421b847d08760a4a010c8cb004202241ac848d086e11f421d833310e60afc02a832500ce0bf42ca88eb0bea106c1b44021891a1214039835906a2008c23e84d50252155c01086870212015a010c05311760494453848d090a01cc1ac8351011210f421d88f10042045c06183ed07de0fa455382f306d10086246848500e60d4421c803100421a142938a70818704a447186830226133202cc48d058e1214039835906a2138408083e1020601641f483f30fd90166081841b09c2123408083e1058e1214039835906a210dc21e80590ffa200c53b86e90ed6061c0bb8a5b11fd0166081841b091a0b1c242807306b20d4423e83e5020a0ccc3f88059086e11f421e84d514ee153c2ab8617030e04c447588dd114e12542cd85a3018614ac4704105886e10ec1614103886e10ec53182e101120da42f78597153103d64a984c3129503ce21b8ac881670e643f540ad886e10ec17d832a810b1f443f04065928e0cf449f40639192018c1d083a31185018e49e83a7118d014e01780b300ad008647488eb00e61214246802f0066082445d83510d02239a00fc33f068624ea000c0211162000446a801f023e239200fc9350002235400f8897004222c40428127024a246c43d81c900aa2b2c54e8064800303cc03180f504be007c44b893507aa014c270848d02020f8402c80211162121423e843912620cb41a987fb067e103c2cc87bf0ffe12c42da815302620c8c18f80010502246c12689fc80a721ec00f81011542225c02c893507aa2b2c2db8102803f24d40828931003e024c029401f803e2304583802d004222c405688d500c610442d7805384be239200fc105126200b401088b101e6018c208801f015628a449a805300b621ec431808f00ce16542fa8b0b125e0bdc339410581e6018c07ac423127103ce03184111266097c47280ed05b2041446a80f311822aa40548217019a16cc2ff83c681e7008445880f5003e00bc0558a2900b6225c12f88e5010a041446a8063082224cc076815d0b72165c548833905b224d4591834301e503d6082825f11ca0084458801f10f6022c16e88c101562a5c16c80211162097c082813709c2239443d808b05ba23045118211121a066c24688d507c2123c51282010156018c208893301da05742de85d7003e00b4514893513fe053407a83d51646249c12087a5051a1d2216ec10511aa0b6412f88e51266018c20882170b5d0416499825f11ca03b40318411004222c40d58127024a225c48d887b010a072402a810485b3097c216806284bf058c0314217873e0e94079420989b61384017803307710716246847d09aa)) (q (ReplayFast.packedGroup 6 0x77c18c43db83be076c325401f8056007a1e4c09d07050f1e01380170b0616ac59483d2878b14fc2c743c38a7e15042bc419d834e06a40ce89d28777022c01580148773278426189e4800725844be89e113be27740018990876f26a44d18987134e255c4ce80e7064e2062001c2df0686000a1d3c3a7064a0c844b443a793de0c9c4b643a58ae20e8e27885090a9e11ec2b443a1898211e21cdc1df0d590dee217842b06eb03f404f8076823b13d43944083805a0472001c083000505c60b884e686db0c0c1c0436b81fe0f4a0e7c971039e26ca1b4c50109fa13fc3c5435188c21f721a2c4bf01090cfe01881b100a109b60b5818682ef09b40bb433d86ea0dcc02841c98392173c22141cb839610fc18c40858a16119426c40118fea0212007c00f002207fa19dc3ff08161baa146c3ff0dd10216042828d10910cae13d8204864712a412643198e26076c359430786320c1a17fc4ef03d21e120dbc1b5036e08620fac20f030106be0ef81d50e61065621b84f309cd0636279853081af146425f8b3503ea0b54542818d0362035c176831714d60d5c181809b148a014206bca8503ea06c40c682d50a3212fc59a82ff0766129c06b80f705ba04741ab40fb813a0df2057c0af01f5013e0ca8197009e004416b4073835e01ca08ec1af0239044e0d78112827f06bc09f431f835e19aa18dc1af0af908a60d7822883e706bc0f94307835e0c6a0afc1af02bd0b2e0d782ca83ef06bc0fb42ff835e0c1a08ac1af02290aee0d782ba83df06bc0f74111835e044217dc1af08990bce0d78a4a822f06bc08b42f1835e2c0a177c1af0c210bb60d78a5285cf06bc52c42e3835e0d1216ec1af14690b6e0d78a28802706bc0094051835e014216cc72f03aa1b72166c5410ef50a3620884bc80730c0c01c40678606019a111c28d044502f606e80bc8443142411042b1871e0ac2161c4ab0959085627a8214857f12243de42af89fa1632152cadf14290a4e27a8a0a851f006c52b40bd814a02f2138c2ab0c09000e06e80a5074e000c576426f835e123c337425f8d3a13a4346424d89e2176a125c4f10aad090612083e9149d090634583f30d3108de2528a8c82cb297c2938826806b059401a421989ea0862049c33506660bec04d838080ef06bc3ca4015802a024a001c59d0bce01dc00182cc846b0b9c17789ea846306bc0178632844315d42b5421f8a1228e210bc5090aea188a0bbca6102ee0dfc11b41c989da29f20d7c1af03b60722102c4f10aee154a0e4c1af03aa19420e2c1e90d6d06be32c81df0c91030e01380c2827304e419a4193886629520bcc27f027504e61858380823f0ad422140f1963a0cf42f840598546269201ac1790b4e0f0a00ec09109c2138c01a801d117604ac09080b901e6021c4444037810e226200ec035003a0494048812b09c6123c098826109c212341f0847d09aa155c0008437087a021c04a888d11d203cc07880c5006e0e5c475818708fa13542ab88dd10721bcc21188f0806f238c01b88dd10721afc37c826f0da100de26d84e3086e10e41098a1d030a08cc10f8a710f0d007601a801d012200dc0908087111a00b40394037806a024427084e3017203cc01b8087111900de27084e3017200dc01a8087000203fc0798887073a23cc212830107a60e7c2e240378122016447588a7010e0254052888d11d203c447383a5006d016601a84e109c6048405c80f3023e021c44e83a511320164479411f810e221c0528037113903ce00e843d0876081201bc03700020e6c1e24035811a00d2065c39b01950226246847d066900d6048887302c600d202ccae5017500d601a887d10de0244439808109b6121424684e1087210ec04483b700b20bdc16b80f306a60004159848d08fa221419a87d281e700cc048887309b6121424784e3087a10ec0a2813d00ca01f443c82630ade004c32b8ac08113220c26d8485091a138c26f84390876135405d82db055e21fc1a9804f05ee0514516888110f221dc11a83a3082e08843c44059812221cc00082b309b6138427184d5023e07f40e2403590de136c27082c7011221b40528883077a03cc1d38001054a0b1c048887309b6121427084e309aa00d402c886b028a04f42b781fd03922b02079c3a710da029400082a5012221cc1598035067621fc212890b0b89022643780f300020a94437813910fe022443581ab10e202a4441833b006904e609c808710d504e6048887300020a94163886f09b6138427184d5035621c405480350672220c1de81fd00020acc246847d066a0dec1ea8881072e2052079c3a7110503361808706806b00d401b80cc81e30d24074c43908762c82066c0cd0b62179c166401f85ca1872000c00114b6007a059c199086e10f40c1819e815b253c0d288fe81272c542c2406d81e6015c5734039886e10e42344023835206840d389010426245200fc001086e10ec30280010cda007a010c0ed01be231a00fc01f00022b8c1788193144e008404980ad00462274447813901da00640d280390bea226c21b843b05860c74261836c8047007c0008023086e11f421e843b00da03b457b80df118e02ac017801301e20b0a036c0ad003e00040c98a270042024c1788ae3004602cc036819f034a00c403988cc80db00040c98a2700da009400f8ae30bf501b600c806d01d2) (ReplayFast.packedGroup 6 0x1e4286862f14be0e4c52e847b09020d4c1ab835505aa012203cc33900f2068c2a94079863a163a015c123001e00aa034c50d09ae27ec1de405d8a7e18bc1c9847d0a3d00ae03a89ca803f026c0c8400f801e052c00f85130f8e15bc2c08abb08f612240498b26804b09741768169068d007e2bc854d0a7e14741e78527079a1484007813d029604a400f8527005601e4045401f805a01cc086805f028e026c0c88139068e01a40e1816904b9003e0918127021e1434290801f001e0d3c1d582d1079e0092027c48d090a0d4a012c3c30a420d3c01982f70a4e04a408481c6801f04a400f8527014200941e783cd00ba0f0c0a4825b0216003c272804f046600c4028818b05d9013e5938298801f052412d85ed077a01a4039805109ce0424169800f052e08ac0f685790372209c136400f801e047402781b8804b04a41e78527079a007c02e83c302920284557832f00d20e14272838f075609745048457088e00940b38232804b149c12d82810202099450082990ae20bec3d88395004a073c12981eb0bba0554283851882ab081c20f825f14e900960ce80250546081c4f189df089e273a034c5ed077a0144153810880bb01741d8815480bb14841e78527079a007c09480a102aa00bc06c83ad00e6014402e815d0a82162c1668069045e08340dc415d8a9e0f14034c10d0686042202ec10d02522abc20c863d09ce04242a7800e803f05740a4825b003e1484293851d035a00fc02e82d1075601a42a08109807e042408580730026139c0b7816b03710176180804707060c2c3af805d08f60d5a0d6c01f02ba096c0a484170a3a0f3c180837108560b2c02883bd006206561b3829882bb007c589806b05390206094813880bb0c04023803f077a139414c8233035a062c12e82ed00ba04e2034c5790a7e096c085807300b307dc14c401f83220de418e808106022ad41cf801f00b2052403482ad00e901a64ac8973131a268403485ea80eb01d40ef80dd080a0a3206ec70907ca1bea03ac1df0e220cec381406b8a8a2b041ff841a80b30434084851d0a4e14840aa80d9075a0ab4132854f058601d429f8343032a1514560841b16360ffc1f2806a803f007c02c829c80eb1bcc0eb856b08fd016620a8544803f149c1bc831d032202041808ab5073e052406e8075055a15e42a3801f082a05742dd860307f2077c19d8710803f007c1518992803f007c2f58058803f005c2d685b114a207840ef82a314fe007a03ac191007601cc086810900ea0ab62b8808680eb1474293852106f20c0455a8aab0af2153c29f84a90756139c25e8a6515462b2419a8aad08b20ab2034c5ad0b6229442ce806903ae01d2015c02b098915ae2b583e507e61d422b5c74d07da1d5a23fc7230e8e174c39342a595f22abc23f82a48acb297413f41a392fe0a8c0d189648aa725dc0d1895c8a9f09f42bc42fd86162b341a642c19302068c4b7411994be0bf41608118864b07c419289af13da20644f84507898625d4283895a86bf0a2c1438724853b0d7c4ec829d136d14d621d8439091a12143d64325864a259c190896a864b0c9419389ec8a33272426189c48117022c4da406b87ce01aa116c153029e08b414c450b83be1c0a258c9ab098626b20f8c99b09862662035c9591382272403589b0832f287c0cb81f104290186258848300c105b614c816d0385126e04f87d2892f125c24d8318888b0c0422240099086002403842bf89820afa17dc10902160bec284c10d04fd111604d837c8557058c1b5418d823a0aac504844503190c360ca8b1a85830cbc2548a5f06660c34160450389aa138c27082e689e72b6406d408d81220232276c27f026913662788552899b029c083449583720142057c4f104fa02ba23cc301070511361c9858e882f151420d83e7082d0d9e27282328057130c01542a5865e172418582fd054a0a9c1a6431194b60ae2006c32f001a0c4453740618622018215cc47d091a0cb206dc4e309c211e2055c0ab01b5097617e82ab163507f6258832e81bf037c271848503fa096c31e40df8a82139c15c825d10d218f206ec0df01b90d7e14d82a313790b960ef81db0d4d06560c38b0d0329073e331835f0cc1021e2a2841b07d21ad203cc29b092900ae55e82a3053a275a012c02506ce271c0e789b5138625c401580871366005c07382e5089e01e2117c22f02de065a1a1c0d908d900ae4e289710686270a012c02b005200944bd418183022a9422640dd81ba260c070898886c70d741af8362898b0a7415189da897b05bc11581fe89630c0409c44ad8cce20a418c4495937e130c4dd423585c208d223cc0b905b511b621d860c86cf0d9c4c540df81ca037a15cc5410aca095c2734087812a021a035c2eb087e0ae40354443835206840d384431399061e1368187089b10f4273444383322b140ce43678986263a045c4c31371005604583270029006600c843f05d6178a1a8c3510fb50ae62c885e50571037607380e501ba267a00fc963003e257a1b2c5790a121f1a1b0c36706ca0d843e0417b82f60862215c7d305961d7c1c040df81d6037c4c24097805a025c028441b83be076c3574369895613141b48620827304e41c1441988fe12441994417835e103e0ed86aa810f021c4b840a9815217e20e3c0a100a101ae0e3806a811b021c04689548803)))) (q (q (ReplayFast.packedGroup 6 0x299c3aa878f050221640de863f031207ac282846b03a501ae049827b012601e4001809700de01ac41640978a1a0e343c0852101bd024e03c83a50a1a000c04b882d0d2201ac1c6809304fd025e03c806f005709fc087802a81270c1c316406f80060fcc037408f8faa0ad4425408b850a14ea03fc24500a101e6001807904f61edc03f408587ea1f3a03cc0790a4e153c04740798116024c3db800300f220943e783e7103901e6001827d012e13c4286807901321ebc3eb87050eee0a1c25182cf03d205dc2f0884d0c8e28c4042409989e209f41c483e50f6a1f7c3bc870d050e0c240f484ef094606ec0bb82af10ae02161a286f480f706bc37140798006099404287af0fae1c143bb880100f201ea042c00304ca02141f287b50fbe201c3bc870d00f70a1c03d4097905e1fa41f8885e8127163c1c6850d021e0f8c3ec830704fd022e04585270af2153c13d808f8f6e000c047882f104a13ec3d086f70ee60a1c16785e10c8e28c42b18715150a1fba047c00304ca023c04987b5108a1c343bc8287071207a427782cf08ea178427e86470dea2a1440380850ac5024e00183e50f5e1c143bb8287059e17843238a310e2a2a1440080790ac5023e42f83e510a9022e5368a5d000601fe03f808b00d62092045c3ed07e62112043c28705161caa042c08507fe102c403408590be0ff4409407990aa01e4422407f90ba01bc416407b896e128c0dd8a6104a217842658a3c80f31014400406f87ca214a035c3e9103901a618d858e801f0b840074061828a04fa02eca73032d016e0d981f480b3138c137402b8f7207ca012c3130561007e00d8638802f005c060400f811e03c2001c7b7010e000c29587b714ba105a006c56b0e7e1d141f4873c800700ac0068003148211ec1c94003800604bc006800314ba210c286800f02a6053c1d6802500b9003600181310006018442185210a1a000c030805b005a01640068311003e2aec18583a10f662afc1d5808b0599018602c800d000604bc00780b102a6053c06783c30af2148429383cd052a163c1d782c5075a0ec40178311059a08bc13f806f023a125202cc00306022ad41e48329001a04bc00783cf0a1a007c55f87c700b200b41a4805b012e05341de827f09ca05ec17640598982053c1d78356803f15e4006c571001e000c097801f0a9615342938061108609f4006800310860c44286853f001e0ebc1d5815109ce095c02c832d06162aea02cc05b005a0a9c02c400d801a0bf455d400d8a1a0f3429f827b001a03641d680d508da0c32006c00d02a10186001812f001e054c0a780d904f60a6200fc003025e000c56d830107920ca455a82b10a96153429f800f003e00bc1d883ad075e03542b8806102a6016c079801302e20d1a030c14d004a0d5c24284e6803f000c098800f029e054402d8301156a00b406d854d0a7e14342b8801e8007000c007807a80bf121c2488356804b095c11640038006003c012853f0a1a02bc52d80888007000c015c00f004b02c40434003801e02c4001809b0006003c180802500c22b0c09980ff013e014423c850d00be050403e834900560ef40fe84d709ca0bb42418531067e06d40b94061801e017c0a2813280bf000c00780250c6a0ce40588133013e11e418e806b058100ae28680690a62119c1388078804b017c0994003801e02c40018025054a105a012c0030056149c290800f013e1474030802d028a050403e834906ca036c1de853f0a9a00940494061805603fc180851d013e126c00185270a42003c03f85410f8e159c51c83a508561d7c0a1803f07560b44173808500c2022e179827e810b2b2458d817f04fd01fe01583010a3a027c2938521001e15e429f809315be01fc561815701b20eb406a808509cd01fe1ac815901620efc1408ac100d6151421086090ac100361de84e504ba0a642c48232800700ac001809900be003c1e6800d00f702c420b400d801a01fa001c02b00be0f0c2938521001e02c4001807b005e03641d883ad01aa0b8c27380850ade2abc59340858af2153c2a6824d079a2c340ff815f02de06e203dc003001e055a001c02b00be149c00780b10286000c2bc85130ace28e41e6858f065e003403a827f05762824564838f077901d6120868d0d3a0fb434b4003874a1534007802b01fe149c02f81430786148405883cd0a3a09342a7816100f602140b2800300660eac165850309ce061c0dc822b0531000e293854f0886000c03a8363046a12c40f883b9047e0d841e34003876e000c0708075064902165348413077901ee1e6832f155e0ccc1548a09163602142c482d7032a0ef202fc301013e0e02015c00f0265007e1a48347077a0964272816c801f04a408781270056003c0a3801f00f6017c045809a80bf163c007802b028e007c03d802d054a0d241528301021a0f3c2868051077a135c2728531036e159200fc02b001e007c02f809b82320cbc20b405f8056003c2c7801f00be051c016810d08320cbc188827f0a1a063410c84e515360bca015c129001e00ac520847b0f26049c1e683930b1e042c520847b072617a40a485130c46299c15f8aad008e00ec0348a190a620ef423484e505da14240be82188057043c015409386020e0c25481388117297c18083830c6212a426984d7027201e656483bc8057048c094800f0056) (q (ReplayFast.packedGroup 6 0x2c013805b00fa02540298ae50176052c29480c3021a11f41258168812b0004159848d08fa04a419a815500e5023e20e894e80fb016c00580d9011e036402d800b027610dc26d84d50a5e11f41c9843d00a601f425984e3043609ca047c47d07260004159848d086e04a419a808d812601a203ec8ad02ce029445f405b826a013406c852902ba00041598437087a016c03e88eb114e232c0ac88ef0cce0ba405381a90d1e0c640ee834a80fb000415984370122107405688b511b2253c47f839d014e27cc21f868f0ff101c61508924809b002c35240278016000415982b915ba009c026809913ea1f22026c001086e024c18d847d025200de125858e804f290c00082b30572002c23e81330b1e19942b8824d1086009c0a782270215009e31d8156803b0004159847d087a06cc53d401b81220254474400b89c610b4005801b020600e402581b5003a031c0938214803b006c081842d007200fc26a84db0a6615dc00584e3036e044c00e805302f1007600d8103085a00e40d881990822007457280270176052c01b401b885a006c07c800b018e090c1788ae50176052c01081ab087210f4563889104261044092808d085e14a40cf8104806f0574082401b885a10bc294857702ba0004159800b082210dc21c843d009a04ec01b827f0486083c56384ad033e0bc4000801b003a2b9405d806d012e17ea026c42f0a5210b42bb815d00161044000801b09b6138426f8437087210f426a8053003a2b9405d806d012e018c02681b303022c141008ac70166161454f85a1116a02f4463404d8016014c2168ae50176025c09480c3021a05a201bc16102c900c600084370cf21a2415a8694801710b420880010566136c246847d087a10ec26a800b006e14cc08180390aee0c0c01f8047036a00c4098833506fa0134062801300fa0b8a026c4e1091a0f8401c81b10332038c000801b087210ec511801d15ca009c17c814b00c6203454f811d07aa2532018c4e3042a00c201bc42d02de002c01b81370422288c57280bb0a52025c0368021003a15dc208827f009a0664082404d891e138c131816f0a5210b40058037026e08445118ae50176025c03682130822101c112819f01bd00de0b785750aee002c208848f09c604c4130803104860314079829902a500c624784e304c20004511816b123e234445f892105d20e5c054400b885a0d6420880010566136c24684e1091e138c21b8439087a10ec26a800b0a66040c01c85770aea117c01f81b715820f8401b857f09da0dbc279801304c62c8c140880d0062034c091849706d100de21684d509b6002c29981350822138424683e10aea2b04081803909c606dc22f85770002123c21b8439101a00c41ea8037058e09fc131828108a2023c40d4037885a136c005810309c20c0c01c804706fa04cc242843907660022018c001129a2bac45b400b8016090c2168411091e28940b685750215002e099842d08220004159809d02de14a400580bb01d20bd41cf8ae5041608c402b8199006227cc174894e806305740af88eb114e02fc465400b82de136c21681350a5215dc04e84e1090a10e41d98031001600dc592837306de002201bc16f0a52138427180010aee104409a80310172015c05980a30016025c036815d009a0c740828091006e0adc453404d885a02740384031812e01b4246842d082200041598485087a10ec0798357009a15fc009802f006202cc06f404d813a0df4088804c82df10b40b6c4db086e10e426a852f149a28ca0a5c14b000105ae54586d90d8d037e00e80210209030e00e80010566248c45688f7117e037c0d280c282d3138c10d8a8b015e0a840ac41678002247c40f88ac8053069c0d088f48043008401441058002006c2fd861d11d617f40b340e381c60414475410b82162b020b3c3971011059613c8113007e00f4124416189b6138c089825b0b95042e14c810b02ad057e04880010036210c44885fa8223044413f415d95ee2bea0acc0010566240a0abc001125622bc57588d281df23744718873039623ba076c4290a5e0dec29940e381de03b4470402991d6038c45d40278052009c45e4155808200ec1c14151919e185418c414d86be1ccc142879682970b7c174893c829314341e58a82828f14342788555000614ca0a2c1cd03a225e2085c287021505061728b32827f0d74208836306b504f61b2856c80d70a44035853a823b047441941238246102c20487f6824720042068832823b077c37e410189fe0a1c22481010c81046614382fe82170a2c38f410986fe0a1426784ba82030e1c060c4ef018103c624280bb06ad0386070869301c20fc433f40e187e60fd433b40df8c8a0e5c1cc899481b3254420e88f081ab0fac37040cf8de2077c40b40c183d2099c2e6404980920d52058c1ed04862a04287876c815f1be413487a281431284220407f848e01fa04dc10f07bd021604d83f30109026e3f383f1105900660008019051e23ea04cc001064e0c8443f409780020bac16f894081271a3434d82b50cf501e6296891680df215c15a87de80d7178458f402b8e1207543a94003805601ac03c827b0006209404b819a805701ac03c80030f6a2094015857100de1e4c422406f8712099403784ef04fa1de2015c06b0006209403c885d07da00ac422406f8c6a201c29e85150bd2) (ReplayFast.packedGroup 6 0xacc21482b90021003e005800900020acc26d848f09c611f426a85330726003c00a8089025e04ac0908016801f002426a84db0a5e019c0048411001600cc016801b0256003a00dc00105660ae4005801f0cee0c844a540198012002c096812f003e026433b401784c2138c005803f087a10dc0c1821b007a00bc0008a0f02d6087448f88ad019622fa008c0630061002e00e831b0012005c212801108fa092c00082b3091a002c09580428017007400d85270022002c23e824b09c6285c18f8001086e078c101816b00321dc4456401b80220c7c0058009003a03fc00b809f0602014423e824b09b6138c26a8531036a006a005c009003a005c04f8301002211f4125852b00fe002a00ec01108fa092c0048017013e000415984370872009c014801d02060c0c024836d027215fc095812101b6050c1b2401d804e005c00480fd013e01dc008847d04960074039831b063e000415984e3086e163c044857f025608a414980db003e05ac02b8143003224640a287408053005c00484db09aa14bc1ba8532804f005c00484db09aa03b2005c31f0015006e10a800a802f004418d800105660ae423e824b0042163a008c009003603fc0018011084a07e2008c01b0012009c00b812f025a0c6c0308059000614d4004812d09c6136c26a8531084e2acc513821904fe0e940088913053624b200bc02700360024502812f002d009e00d800300120c14155401b80120004159848d08fa006c0138a49085204bc039812d066a0de426d848d091e10f44ff82db05de019407840278012006c04f80010566136c23e84d506060dd42998429025e04e200dc009025a006c00082b30572026400f80238db6077c3e7402182c6002200fc9f50001006e09780088033000447b843f1245003e00082b31296250c44283a7001e228a00ac001086e0384049400b82d62492004c00b002a00242958524802b002403888f08013002c0018009002a0c04383800b0006002400a830107a603dc38c811b0032006c3e940198032002c0018009019a005200cc00b002a0c0400480030e320f4c07b8019003700041598089025215fc06d40198016000c004871908fa0e4c0344015802a00240058003003e14ac00c853708fa00041598831057210e421d879f086e10f45598127101a29ec0148131013212b400d841f0dae056c1dd887e803710dc21c83510fbd006600a800b003e14ac29b847d0036000415982b9001210e421d80030f3e10dc21e8ab3004202640d48a7b095a009c549839d0cea0062010c00b000600245598015003e14ac29b847d00020acc15c843d0252290c2c78571108629ec560804f00460a8c01b401f88fa005400082b3057200241c980f5010a00d441240158012002c001830515a20f4a004c00b09b61354004801f08460084298813104260052010c00b003e108c03c401f803e002c00481271486000c010852b0aea14dc5608535006e0a8c28d812311d900de48789130986048a010c47d003e000415982b90012049c521839301ea04c404c87cf0efa1f9a00fc00b0a5a0082004c00b0012108c293852b087210ec001879f000200dc47488a711c2146c47388ed1436039c00f40378016002429585270a6e00041598423057210dc21c8a93073a00dc04c87cf0f9611843e640378016002429580011526108c00d841102521334406400988760004159848d086e11f400483770afe04a4208843b087a00dc0178013014623c40008091020e22e201bc4e109c602e4079814e801300dc26d84d50a62281400a84390016000c21883d1090a027400480fa806f01e400540038796000a01ac001086e01ba011c4e30432008a013c0e501d622aa010c527122d005e295801580020acc21b815080170004159843708fa10f421d800b002a040c00b8021004e00d401c824b05722b7404981170b1d00d6271804b036a085406340278042049c00b4021802a14940108017002a040c0058001056611f40138adc8043005c00a81030016138c0108a17030a080c32f80728043005c00a800b02060004159847d0042009e01c8303008e0202010c001056610dc15c8020802f0054292800b002a040c01b803900020acc23e8047060604e40268131002a040c01b8039036a06c40cc800109c6086401388eb114e232c4708ad311ba237c174803503ba005a013c41d004d00de0058add0d49005e47588a71196056432e8016804f0a8c488402391d22b4c09f40158016009c1098015024e0494011805b00a5008e013801500020acc246847d024a0cd400584370a520364010c09300e5005602a813700020acc02a8037004e084c21b821114462b9401080bb00da052c03e8529095a008c047841d0352236400a88808047009c108807d0a52288c01b8ae5017601b40a5802301bd01f600082b3091a11f402a83351486002c2264055804e084c00082b3086e04c402a852900fa23743338839063101f6013813100aa002c294821300b70a84000843711c6247c47b8923072e1074410405588fa009c098824b006e027452180f90016136c26a852f00ea01da01bc02700160004159843708fa00dc09382b915ba092c046403780160004159848d08fa00dc1988add01320152029c001086e03ba01bc02700160004159847d0572290c0988036804f016c013800b012a04ec03e8529003a))) (q (q (ReplayFast.packedGroup 6 0x37200dc04703be0754003802b0e9e0f943aa4015894a007a009c0151582004c00b83e507ce13c42b886310045005e003801c802b004c0038015002e006c55b805880372adc1f2804a802f005c00a8013073e006c1f3802707ca13dc3b3826509fe100c143855f0c82280c01081c5059e1ab2010c6bf03be1dca00dc0070042004c00b8007003600dc3bb4017846e00560098015073e0c8c01380070071005600b8013002a0e7c0038031165e009c01cc3e7007100c635c81df0ec10056278801700260e7c02083e7004e2cbc3b38265002a12ac25c871c802b0a1c27f84030abe19045018601071611c429c8643002a18a40188255009a0f5c30d404d892e1274362403188ee00c200ac4c9002a022c3534041806e0e7c0038777165e009c01cc3f1004100de1cf800700420fc401381df165e1b0200bc01309fe100c29c8007002e00dc13381e9050e11cc2af864114060b3c18c81930716008201bc013002e00dc00383e7004100de009839f004e005c191804a802f0e7c00d83f1004e0f94003832300b1004e015803300260e945608017073e001c015803700820fac38181df108900de01584f10ece0c8c13281190071005e015804c80270e94009802b073e2cbc0208033000e0fac285401380560e7c5978041006600ac00383eb1089001e58b80070f6e0b6401b83f1019d001e02881df073e001c00b8027165e00dc02b804f0282100c08080130d59005e01b801700a300dc027839f000e016c013805707e2014437b405b80ae013c0038b2f0ab61904501805b0dee0b3c3b9405b800e13c43b38265165e015c307808705fe050202bc60f00ae174200bc3f1002d015e3078056809f183c18a804f0d9e077c3ce404f89e2016c3b38265165e001c18a804f00ba04640ef86bc80bb04643b7404f862a013a02dc39f000e009c01b831507e2013e37381df0fdd00de01b87b70056013c0198007062a016c37581df100d016e015805b0d86040437f405b80560a1c0ef877908ba20da027c02b0c1e00e636a81df0f69001e1d2802b0baa043c18787b7009e001c1f88b370071001e003804f8ae2112a026c6c303be1de2015c57707462bbc015804f009a15dc0128026809f013c015404b802e1e82021c2870516010a015c577089600ac195857709f2016c41f8577089615dc26c826515de15dc012802100ba077c426804b0eed017614386c105fe1bf2025c04b03be1f5a02dc0590aee112a02cc7af00af076c021403f815e09ac01f4055821a04da029c5010c4d014614381bb04d21c6a027c3eb008d0136026873303aa1b92026c3eb0926001c1f587e8809707a415a811f0392182c14d870e808f005c024404587ce2cbc01140438d52077c3954041804e1f8a01ec3e7004500ee268874e8073009c3f4402f879610b2012c3cb0c49008640e81db0e79005626484c704d22ae2001c2d5000600841da400385aa000a009c1e904ce002a007c00f03dd0046009800f87b619540ea865a801312dc05040038796145c25f8b35150a0c1451781b10006129c07b805101ae148c293804114560dc40418a0d016e017c0128317002a0044007801303f60cda001ca85060a28bc0d88517097e2cd4503802f00a2149c296800306e2020c33880090b1d00be1d685d88007135c0014021950a28bc0d8802f01a20cf4010400d900a00e45038217001a00e4503821703aa1bca01cc043007a27dc19c8039057a01143dd803b107a20b44308387086613ac41a87168073085c09e8281008600f44fb8339008a1d743dd86a10d3e00ec41e8865105a217429e883b086a06241c383c10c5608e43bf804704ca017401c885307f62754295829f13a1011e1c38189096a10d40f5853d0c7e088c2ef85dd047608f40ec86130c52114c22a84eb0592118a022c217008600f44fb80450092011c1f9883680931d0c0ea86f6808f13a41c3846f07e61e3a022c7a107e61ed2021c1db03be1ab40ef82170d620fcc35a400f89ea0bcc007404185aa116a01fc2770da100f6260821e807720444fb879080732c5c18a87f107e21f1201ac3df07ba122426e856880070eac1c6800307960d34240830b0aa2163a017c02f13cd00ce39f81db104900c612783d8805b079c01d402785b213fc01980270b8e190c016827b006a0e2c01c8483094a0434288826103ca00c401dc5390326100201cc24d005900d601680330c1e077c36f4033805a19f408a87d706561f7c1f287ce805b00a4019802d0f9e00e43eb83e5006a1f7a01cc02d006f2a34240809a806b15dc27c403385b213fc01385c70c82190c2fb8029005a09f429c81df0db60e1c10286e108060ea4064823701620c64364843309d612ba016c02d0ed200c60ef86ba805b009c16c826705fe13fc0e2872c80531c940ea86cc804f1564144828b029a09ec51d8720800311140228001029d008625f8a6b146e0b543ac839105b9007e232818e803b106c598401b850e099c17f4019835e103c03d401783b60e6a000c0010b51005600080b48023000428f400f8002139a005c4b900d500260a385770291000601080010016010400484db09c217b41b540018016002400780010242185c52180748003004400082b3001e002c01d804108fa04e2008c4d500020acc007800b08fa0ae400a80190aad003e007800b041200cc01780090002) (ReplayFast.packedGroup 4 0x86010800a803f002c0b1836f005e007c010c3ed09fe00ea00fc70103aa1d2a00dc00b00362c5c24c401b80161284382801987da002a00ac00d158100060b180150a860c5408787b7162e2ac426b84dd003205d421780010861006600584e907ee1e0c3e180530dc5005600583ed001613a442a878d0e0a002c2808289068212e43a7400d801615d41108515001a299c00a83ed0e9e213c3d7878d10020a0c01288328027002c1f6884507ee2c5c3ef4011893e001c0848618801f2c5c02383f70031001e007801b04ee001a007c01b04ea09dc00786c107da1afa007c163002609940868a3b0a2201540df800f026a120c24581c1015603140a780111576210c3f282a71441006e0098265159d004e009826b04ee0fb436983f7162e00a200bc1bd052212e42ae4007800e1bca00ac575021e00d2009c007007d002e35a8007874a001c00d802b0016004c37f86fd07ca1bc2005c017003e006c01580210066002c59780d4801700ac386802b00661b0c2778389002a001436a82670d6207a4015828708ea13f4385800b01ae0cea00ac02b006613bc27885390d960a242808a950c861904543802d01821c2c36a83230029008600f83e507fe13c400d8021007a0c8c3b382650da21afc0f4800b0d5900861f28044803f00ac00d8711000e)) (q (ReplayFast.packedGroup 2 0x1edc58b8a3f000a13fc2ad84d10e71001600587f705b21ea4008874a8007002c00384e90a9218dc4fc8003002e006438288011066002400287ae802f002c1f6855b1001000e005800709d2152431b89f90006007c01080228007002c00385490c6e0014001804312121d9400b875a8047002c41983ef05b1) (ReplayFast.packedGroup 1 0x2002c007801d03b6077c1f686ac8003012400583f300260034000800b09d2001c00a801b0a9218dc4fc8003062a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15561 : (runProg 6 (evenMask 217) (s15561,get4 s15561 0) p15561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h15 h24 h32 h46 h64 h78 h79 h86 h87 h96 h106 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u88 := (R u24 Z1182 24)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s15561 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5728 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1288,Z2406,Z3735⟩,⟨⟨Z334,Z6010,Z334,Z334⟩,Z1553,(R u117 Z2740 117),Z4520⟩,⟨⟨Z599,Z6394,Z599,Z599⟩,(R u68 Z1862 68),(R u57 Z3012 57),(R (R Z5161 u86 86) u120 120)⟩,⟨⟨(R Z911 u86 86),(R (R Z7035 u64 64) u111 111),(R Z911 u86 86),(R Z911 u86 86)⟩,(R Z2081 u120 120),Z3341,(R Z5414 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5768 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1358,(R Z2479 u64 64),Z3826⟩,⟨⟨(R Z384 u88 88),Z6094,(R Z384 u88 88),(R Z384 u88 88)⟩,(R u32 (R u24 Z1620 24) 32),(R u53 Z2762 53),(R Z4715 u120 120)⟩,⟨⟨(R u78 Z680 78),(R Z6558 u111 111),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u46 Z1935 46),(R u124 Z3090 124),(R Z5210 u87 87)⟩,⟨⟨(R u24 (R u4 Z982 4) 24),(R Z7199 u111 111),(R u24 (R u4 Z982 4) 24),(R u24 (R u4 Z982 4) 24)⟩,Z2194,Z3413,(R (R Z5547 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5817,(R u68 Z163 68),(R u68 Z163 68)⟩,(R Z1418 u60 60),Z2582,Z3882⟩,⟨⟨Z464,Z6202,Z464,Z464⟩,(R Z1762 u106 106),(R u117 Z2846 117),(R Z5080 u86 86)⟩,⟨⟨(R u79 Z736 79),Z6646,(R u79 Z736 79),(R u79 Z736 79)⟩,Z1990,(R u121 (R u117 Z3142 117) 121),(R (R Z5271 u87 87) u106 106)⟩,⟨⟨(R u117 Z1069 117),(R Z7465 u111 111),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2243,Z3489,Z5656⟩⟩,⟨⟨⟨Z225,(R Z5858 u120 120),Z225,Z225⟩,Z1498,Z2667,Z4328⟩,⟨⟨(R u4 Z554 4),Z6306,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u4 Z1825 4),(R u121 Z2942 121),(R Z5131 u86 86)⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z6833,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,Z2040,(R Z3235 u64 64),(R Z5336 u120 120)⟩,⟨⟨(R u32 (R u24 Z1200 24) 32),(R Z7720 u111 111),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,(R Z2346 u110 110),Z3596,Z5691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5737,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1305,Z2413,Z3758⟩,⟨⟨(R u4 Z341 4),Z6034,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u32 Z1560 32),(R u117 Z2744 117),(R Z4556 u106 106)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z6442,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,(R u53 Z1879 53),(R u124 (R u121 Z3026 121) 124),(R Z5171 u86 86)⟩,⟨⟨Z935,Z7071,Z935,Z935⟩,(R u57 Z2089 57),Z3355,Z5474⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5779 u106 106) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1375,Z2500,Z3837⟩,⟨⟨(R u1 Z398 1),Z6114,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1692 65),(R u117 Z2787 117),(R (R Z5059 u86 86) u87 87)⟩,⟨⟨(R u78 Z686 78),Z6578,(R u78 Z686 78),(R u78 Z686 78)⟩,Z1954,(R u124 Z3096 124),(R Z5228 u87 87)⟩,⟨⟨(R u24 (R u4 Z989 4) 24),Z7272,(R u24 (R u4 Z989 4) 24),(R u24 (R u4 Z989 4) 24)⟩,Z2212,Z3420,(R Z5555 u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5822,(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z1441 u96 96),Z2607,(R (R Z4122 u86 86) u87 87)⟩,⟨⟨Z493,(R Z6222 u111 111),Z493,Z493⟩,Z1773,(R u57 Z2918 57),(R Z5090 u86 86)⟩,⟨⟨(R u79 Z743 79),Z6666,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2010,(R Z3180 u64 64),(R Z5277 u87 87)⟩,⟨⟨(R u24 Z1090 24),(R Z7486 u111 111),(R u24 Z1090 24),(R u24 Z1090 24)⟩,(R Z2268 u60 60),Z3550,(R Z5665 u106 106)⟩⟩,⟨⟨⟨Z251,(R Z5871 u120 120),Z251,Z251⟩,(R u32 Z1502 32),(R Z2715 u120 120),(R Z4384 u106 106)⟩,⟨⟨(R u4 Z561 4),Z6326,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u4 Z1833 4),(R u57 Z2952 57),(R Z5140 u86 86)⟩,⟨⟨(R u65 Z843 65),(R Z6862 u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2052,(R Z3258 u111 111),(R Z5359 u120 120)⟩,⟨⟨(R u57 Z1242 57),Z7743,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u46 Z2351 46),Z3641,(R Z5704 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5748 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1326,Z2454,Z3787⟩,⟨⟨(R u24 (R u4 Z351 4) 24),Z6050,(R u24 (R u4 Z351 4) 24),(R u24 (R u4 Z351 4) 24)⟩,Z1568,(R u117 Z2749 117),(R (R Z4576 u106 106) u120 120)⟩,⟨⟨(R u78 Z631 78),Z6514,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u117 Z1907 117),(R u121 Z3036 121),(R Z5177 u86 86)⟩,⟨⟨(R Z966 u87 87),Z7122,(R Z966 u87 87),(R Z966 u87 87)⟩,(R u121 Z2125 121),Z3375,(R Z5504 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5789,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1390,(R (R Z2504 u110 110) u111 111),Z3861⟩,⟨⟨(R u65 Z422 65),Z6138,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1706,(R u53 Z2817 53),(R (R Z5066 u86 86) u87 87)⟩,⟨⟨(R u78 Z695 78),Z6606,(R u78 Z695 78),(R u78 Z695 78)⟩,Z1973,(R u124 Z3100 124),(R (R Z5254 u87 87) u120 120)⟩,⟨⟨(R u68 Z1006 68),(R Z7408 u111 111),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2225,Z3427,Z5564⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5830,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1469,Z2634,(R (R Z4174 u86 86) u120 120)⟩,⟨⟨Z529,Z6254,Z529,Z529⟩,Z1802,(R u57 Z2929 57),(R (R Z5105 u86 86) u106 106)⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z6686 u64 64),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,Z2026,Z3206,(R Z5290 u87 87)⟩,⟨⟨(R u24 Z1137 24),(R Z7585 u111 111),(R u24 Z1137 24),(R u24 Z1137 24)⟩,(R u124 Z2285 124),Z3574,(R Z5670 u106 106)⟩⟩,⟨⟨⟨(R Z277 u86 86),Z5966,(R Z277 u86 86),(R Z277 u86 86)⟩,Z1509,(R u53 Z2726 53),Z4416⟩,⟨⟨(R u68 Z574 68),(R Z6346 u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u4 Z1838 4),(R u124 (R u121 Z2973 121) 124),(R (R Z5148 u86 86) u106 106)⟩,⟨⟨(R u65 Z854 65),Z6940,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2060,(R u124 Z3291 124),(R Z5376 u106 106)⟩,⟨⟨(R u121 Z1270 121),(R Z7820 u111 111),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u46 Z2359 46),Z3690,(R Z5715 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5761 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1338,Z2461,Z3801⟩,⟨⟨(R u68 Z365 68),Z6074,(R u68 Z365 68),(R u68 Z365 68)⟩,(R (R Z1601 u87 87) u96 96),(R u53 Z2755 53),Z4644⟩,⟨⟨(R u79 Z639 79),Z6534,(R u79 Z639 79),(R u79 Z639 79)⟩,(R u117 Z1914 117),(R u121 Z3040 121),(R (R Z5189 u86 86) u120 120)⟩,⟨⟨Z970,(R Z7160 u111 111),Z970,Z970⟩,(R u46 Z2149 46),Z3384,Z5534⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5801,(R u4 Z158 4),(R u4 Z158 4)⟩,(R u32 Z1395 32),(R u121 (R u117 Z2544 117) 121),Z3875⟩,⟨⟨Z436,(R Z6166 u64 64),Z436,Z436⟩,Z1738,(R u53 Z2821 53),(R Z5074 u86 86)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z6626 u64 64),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,Z1977,(R u57 (R u53 Z3116 53) 57),(R (R Z5264 u87 87) u120 120)⟩,⟨⟨(R Z1018 u88 88),Z7442,(R Z1018 u88 88),(R Z1018 u88 88)⟩,Z2239,Z3469,Z5579⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5843 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1475,Z2661,(R (R Z4238 u87 87) u120 120)⟩,⟨⟨(R u79 Z538 79),Z6274,(R u79 Z538 79),(R u79 Z538 79)⟩,Z1815,(R u121 Z2934 121),(R Z5113 u86 86)⟩,⟨⟨Z758,(R Z6790 u111 111),Z758,Z758⟩,Z2030,Z3211,(R Z5297 u87 87)⟩,⟨⟨(R u32 (R u24 Z1190 24) 32),(R Z7702 u111 111),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,Z2321,Z3589,Z5685⟩⟩,⟨⟨⟨Z304,Z5994,Z304,Z304⟩,(R u78 Z1532 78),(R u53 Z2736 53),Z4480⟩,⟨⟨(R u68 Z586 68),Z6370,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u68 Z1854 68),(R u121 Z2979 121),(R (R Z5155 u86 86) u106 106)⟩,⟨⟨Z885,Z6961,Z885,Z885⟩,(R Z2077 u120 120),(R (R Z3314 u96 96) u120 120),(R Z5399 u120 120)⟩,⟨(R u121 Z1277 121),(R u46 (R Z2372 u14 14) 46),Z3725,Z5724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5730,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1299,Z2407,Z3743⟩,⟨⟨(R u4 Z335 4),(R Z6018 u111 111),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u32 Z1554 32),(R u117 Z2741 117),Z4524⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z6398 u64 64),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,(R u68 Z1863 68),(R u57 Z3013 57),(R Z5165 u86 86)⟩,⟨⟨(R Z913 u86 86),Z7038,(R Z913 u86 86),(R Z913 u86 86)⟩,(R Z2082 u120 120),Z3351,(R Z5450 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5769 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1363,Z2497,Z3830⟩,⟨⟨Z387,(R Z6098 u64 64),Z387,Z387⟩,(R u32 (R u24 Z1623 24) 32),(R u53 Z2763 53),(R Z4718 u120 120)⟩,⟨⟨(R u78 Z681 78),Z6562,(R u78 Z681 78),(R u78 Z681 78)⟩,(R u46 Z1938 46),(R u124 Z3092 124),(R (R Z5212 u87 87) u106 106)⟩,⟨⟨(R u4 Z984 4),Z7242,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2196,Z3415,(R Z5549 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5818,(R u68 Z164 68),(R u68 Z164 68)⟩,(R u124 Z1424 124),Z2585,Z3883⟩,⟨⟨(R Z466 u14 14),Z6206,(R Z466 u14 14),(R Z466 u14 14)⟩,(R Z1763 u106 106),(R u24 Z2878 24),(R Z5081 u86 86)⟩,⟨⟨(R u79 Z737 79),(R Z6650 u64 64),(R u79 Z737 79),(R u79 Z737 79)⟩,Z1995,(R u121 (R u117 Z3148 117) 121),(R (R (R Z5273 u87 87) u106 106) u120 120)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),Z7468,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,Z2264,Z3491,(R Z5659 u120 120)⟩⟩,⟨⟨⟨Z228,(R Z5859 u120 120),Z228,Z228⟩,Z1499,(R Z2692 u60 60),Z4344⟩,⟨⟨(R u4 Z555 4),Z6310,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u4 Z1827 4),(R u121 Z2943 121),(R (R Z5134 u86 86) u120 120)⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z6837,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,Z2044,Z3237,Z5338⟩,⟨⟨(R u24 Z1205 24),Z7721,(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R Z2347 u111 111),Z3613,Z5692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5741,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1310,Z2415,Z3775⟩,⟨⟨(R u4 Z345 4),Z6038,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u32 Z1562 32),(R u117 Z2745 117),(R Z4560 u106 106)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z6494,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,(R u117 Z1900 117),(R u124 (R u121 Z3027 121) 124),(R Z5173 u86 86)⟩,⟨⟨Z945,Z7076,Z945,Z945⟩,(R u57 Z2095 57),Z3357,Z5476⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5781 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1378,(R (R Z2501 u110 110) u111 111),Z3839⟩,⟨⟨(R u65 Z415 65),Z6126,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1694 65),(R u53 Z2808 53),(R (R Z5061 u86 86) u87 87)⟩,⟨⟨(R u78 Z689 78),Z6582,(R u78 Z689 78),(R u78 Z689 78)⟩,Z1963,(R u124 Z3097 124),(R (R Z5231 u87 87) u120 120)⟩,⟨⟨(R u4 Z990 4),(R Z7280 u111 111),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2217,Z3422,Z5559⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5823,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1450,Z2608,(R (R Z4124 u86 86) u87 87)⟩,⟨⟨(R Z514 u15 15),Z6234,(R Z514 u15 15),(R Z514 u15 15)⟩,Z1782,(R u57 Z2920 57),(R Z5095 u86 86)⟩,⟨⟨(R u79 Z745 79),(R Z6670 u64 64),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2013,Z3197,(R (R Z5281 u87 87) u120 120)⟩,⟨⟨Z1093,(R (R Z7487 u64 64) u111 111),Z1093,Z1093⟩,(R u124 Z2274 124),Z3563,(R Z5666 u106 106)⟩⟩,⟨⟨⟨(R Z254 u14 14),Z5954,(R Z254 u14 14),(R Z254 u14 14)⟩,(R u32 Z1504 32),(R u53 Z2722 53),Z4388⟩,⟨⟨(R u4 Z563 4),Z6330,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u4 Z1834 4),(R u57 Z2954 57),(R Z5141 u86 86)⟩,⟨⟨(R u65 Z845 65),(R Z6871 u111 111),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2053,(R Z3260 u111 111),Z5365⟩,⟨⟨(R u57 Z1248 57),Z7801,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u46 Z2353 46),Z3647,(R Z5708 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5749 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1328,(R u46 Z2456 46),Z3789⟩,⟨⟨(R u4 Z352 4),Z6062,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u79 Z1591 79),(R u117 Z2751 117),(R Z4584 u106 106)⟩,⟨⟨(R u78 Z633 78),(R Z6522 u111 111),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u117 Z1909 117),(R u121 Z3037 121),(R (R Z5179 u86 86) u120 120)⟩,⟨⟨Z967,(R Z7125 u111 111),Z967,Z967⟩,(R u121 Z2126 121),Z3376,(R Z5505 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5792 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1391,(R u57 (R u53 Z2512 53) 57),Z3866⟩,⟨⟨(R u65 Z424 65),Z6146,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1712,(R u53 Z2818 53),(R (R Z5067 u86 86) u87 87)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z6610,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,(R Z1974 u110 110),(R u124 Z3101 124),(R Z5257 u87 87)⟩,⟨⟨(R u68 Z1010 68),Z7417,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2236 u111 111),Z3430,Z5567⟩⟩,⟨⟨⟨Z175,(R Z5833 u120 120),Z175,Z175⟩,Z1470,Z2635,(R (R Z4175 u86 86) u120 120)⟩,⟨⟨(R u79 Z531 79),Z6258,(R u79 Z531 79),(R u79 Z531 79)⟩,Z1805,(R u121 Z2930 121),(R Z5107 u86 86)⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z6710 u64 64),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,(R Z2027 u111 111),(R Z3207 u110 110),(R Z5291 u87 87)⟩,⟨⟨Z1155,Z7586,Z1155,Z1155⟩,(R Z2290 u106 106),Z3575,Z5680⟩⟩,⟨⟨⟨Z281,Z5970,Z281,Z281⟩,(R u32 Z1511 32),(R u53 Z2729 53),Z4420⟩,⟨⟨(R u68 Z577 68),Z6350,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u68 Z1848 68),(R u124 (R u121 Z2974 121) 124),(R (R Z5149 u86 86) u106 106)⟩,⟨⟨Z859,(R Z6943 u111 111),Z859,Z859⟩,Z2061,Z3293,(R (R Z5378 u106 106) u120 120)⟩,⟨⟨(R u121 Z1271 121),(R (R Z7831 u64 64) u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u46 Z2360 46),Z3691,Z5717⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5763 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1339,(R u46 Z2465 46),Z3803⟩,⟨⟨(R u68 Z367 68),Z6078,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u32 (R u24 Z1611 24) 32),(R u53 Z2757 53),Z4652⟩,⟨⟨(R u79 Z640 79),Z6538,(R u79 Z640 79),(R u79 Z640 79)⟩,(R u117 Z1917 117),(R u121 Z3041 121),(R Z5192 u86 86)⟩,⟨⟨(R u4 Z973 4),(R Z7170 u111 111),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2151,Z3385,Z5536⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5807 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,(R u32 Z1399 32),(R u121 (R u117 Z2550 117) 121),Z3876⟩,⟨⟨Z440,Z6174,Z440,Z440⟩,Z1744,(R u53 Z2822 53),(R Z5076 u86 86)⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z6630,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,Z1982,(R u57 (R u53 Z3122 53) 57),(R Z5267 u87 87)⟩,⟨⟨(R u53 Z1032 53),Z7455,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2240 u111 111),Z3470,(R Z5582 u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5845,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1476,Z2663,(R (R Z4240 u87 87) u120 120)⟩,⟨⟨Z543,Z6286,Z543,Z543⟩,Z1817,(R u121 Z2936 121),(R (R Z5128 u86 86) u106 106)⟩,⟨⟨(R u32 Z777 32),Z6791,(R u32 Z777 32),(R u32 Z777 32)⟩,Z2032,(R Z3232 u64 64),(R (R Z5303 u87 87) u120 120)⟩,⟨⟨(R u32 (R u24 Z1191 24) 32),Z7703,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,(R (R Z2342 u110 110) u111 111),Z3591,Z5687⟩⟩,⟨⟨⟨(R u79 Z316 79),Z5998,(R u79 Z316 79),(R u79 Z316 79)⟩,(R u78 Z1536 78),(R u117 Z2737 117),Z4488⟩,⟨⟨(R u68 Z587 68),Z6374,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u68 Z1857 68),(R u121 Z2981 121),(R (R Z5156 u86 86) u106 106)⟩,⟨⟨Z892,Z6964,Z892,Z892⟩,Z2078,Z3318,Z5401⟩,⟨(R u121 Z1279 121),Z2402,Z3726,Z5725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5731,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1300,Z2409,Z3754⟩,⟨⟨(R u4 Z339 4),(R Z6026 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u32 Z1555 32),(R u117 Z2742 117),Z4536⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z6418,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,(R u68 Z1864 68),(R u57 Z3014 57),(R (R Z5168 u86 86) u120 120)⟩,⟨⟨Z914,Z7042,Z914,Z914⟩,Z2083,Z3352,Z5456⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5770 u106 106) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1372,Z2498,Z3833⟩,⟨⟨(R u1 Z389 1),Z6106,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u1 Z1663 1),(R u117 Z2784 117),(R Z4720 u120 120)⟩,⟨⟨(R u78 Z683 78),(R Z6566 u64 64),(R u78 Z683 78),(R u78 Z683 78)⟩,(R u46 Z1939 46),(R u124 Z3094 124),(R Z5223 u87 87)⟩,⟨⟨(R u4 Z986 4),(R Z7245 u111 111),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2198,Z3417,Z5551⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5819 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u124 Z1435 124),Z2602,Z3884⟩,⟨⟨(R u78 Z472 78),Z6210,(R u78 Z472 78),(R u78 Z472 78)⟩,(R Z1764 u106 106),(R Z2880 u64 64),(R (R Z5084 u86 86) u120 120)⟩,⟨⟨(R u79 Z739 79),Z6654,(R u79 Z739 79),(R u79 Z739 79)⟩,Z2004,(R u121 (R u117 Z3149 117) 121),(R (R Z5275 u87 87) u106 106)⟩,⟨⟨(R u24 Z1087 24),(R Z7476 u111 111),(R u24 Z1087 24),(R u24 Z1087 24)⟩,(R Z2266 u60 60),Z3495,Z5661⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5864 u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,Z1500,(R u124 Z2694 124),Z4376⟩,⟨⟨(R u4 Z557 4),Z6318,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u4 Z1828 4),(R u121 Z2944 121),(R Z5137 u86 86)⟩,⟨⟨(R u1 Z814 1),(R Z6838 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2046,Z3244,Z5352⟩,⟨⟨Z1235,(R Z7730 u111 111),Z1235,Z1235⟩,(R u46 Z2349 46),Z3620,(R Z5698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5743 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1319,Z2418,Z3780⟩,⟨⟨(R u24 (R u4 Z346 4) 24),Z6042,(R u24 (R u4 Z346 4) 24),(R u24 (R u4 Z346 4) 24)⟩,Z1564,(R u117 Z2747 117),(R Z4564 u106 106)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z6502,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,(R u117 Z1903 117),(R u124 (R u121 Z3028 121) 124),(R (R Z5174 u86 86) u120 120)⟩,⟨⟨Z958,(R Z7079 u111 111),Z958,Z958⟩,(R u121 Z2121 121),Z3359,(R Z5484 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5784 u106 106) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1379,(R (R Z2502 u110 110) u111 111),Z3841⟩,⟨⟨(R u65 Z418 65),Z6130,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1698 65),(R u53 Z2809 53),(R (R (R Z5063 u86 86) u87 87) u106 106)⟩,⟨⟨(R u78 Z690 78),(R Z6590 u111 111),(R u78 Z690 78),(R u78 Z690 78)⟩,(R Z1971 u110 110),(R u124 Z3098 124),(R (R Z5248 u87 87) u106 106)⟩,⟨⟨(R u68 Z999 68),(R Z7290 u111 111),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2219,Z3424,Z5561⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5824 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1455,Z2610,(R Z4126 u86 86)⟩,⟨⟨(R Z515 u15 15),Z6238,(R Z515 u15 15),(R Z515 u15 15)⟩,Z1787,(R u57 Z2922 57),(R Z5103 u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z6678 u111 111),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2024 u111 111),Z3199,(R Z5285 u87 87)⟩,⟨⟨(R u24 Z1134 24),Z7520,(R u24 Z1134 24),(R u24 Z1134 24)⟩,(R u124 Z2276 124),Z3566,(R Z5667 u106 106)⟩⟩,⟨⟨⟨(R u78 Z263 78),Z5958,(R u78 Z263 78),(R u78 Z263 78)⟩,Z1505,(R u53 Z2723 53),Z4392⟩,⟨⟨(R u4 Z564 4),(R Z6338 u111 111),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u4 Z1836 4),(R u57 Z2955 57),(R Z5142 u86 86)⟩,⟨⟨(R u65 Z849 65),(R Z6873 u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2056,(R Z3261 u111 111),Z5366⟩,⟨⟨(R u121 Z1265 121),(R Z7805 u111 111),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u46 Z2354 46),Z3651,(R Z5709 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5753 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1336,(R u46 Z2458 46),Z3792⟩,⟨⟨(R u24 (R u4 Z353 4) 24),Z6066,(R u24 (R u4 Z353 4) 24),(R u24 (R u4 Z353 4) 24)⟩,(R u79 Z1595 79),(R u117 Z2752 117),Z4600⟩,⟨⟨(R u78 Z635 78),Z6526,(R u78 Z635 78),(R u78 Z635 78)⟩,(R u117 Z1911 117),(R u121 Z3038 121),(R (R Z5183 u86 86) u120 120)⟩,⟨⟨(R Z968 u87 87),Z7129,(R Z968 u87 87),(R Z968 u87 87)⟩,(R u121 Z2128 121),Z3380,Z5527⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5795,(R u4 Z152 4),(R u4 Z152 4)⟩,Z1393,(R u57 (R u53 Z2518 53) 57),Z3868⟩,⟨⟨(R u65 Z427 65),Z6150,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1729,(R u53 Z2819 53),(R (R Z5071 u86 86) u87 87)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z6618 u111 111),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,(R Z1975 u110 110),(R u124 Z3102 124),(R Z5262 u87 87)⟩,⟨⟨(R u68 Z1012 68),Z7438,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2237 u111 111),Z3443,(R Z5568 u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5834 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1471,Z2639,(R (R Z4176 u86 86) u120 120)⟩,⟨⟨(R u79 Z532 79),Z6262,(R u79 Z532 79),(R u79 Z532 79)⟩,Z1808,(R u121 Z2932 121),(R Z5108 u86 86)⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z6716,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,(R Z2028 u111 111),(R Z3208 u110 110),(R (R Z5294 u87 87) u120 120)⟩,⟨⟨(R u32 (R u24 Z1184 24) 32),(R Z7624 u111 111),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,(R u46 Z2299 46),Z3579,Z5682⟩⟩,⟨⟨⟨(R Z302 u15 15),Z5974,(R Z302 u15 15),(R Z302 u15 15)⟩,(R u32 Z1513 32),(R u53 Z2732 53),(R Z4475 u106 106)⟩,⟨⟨(R u68 Z580 68),Z6358,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u68 Z1851 68),(R u124 (R u121 Z2976 121) 124),(R (R Z5150 u86 86) u106 106)⟩,⟨⟨Z864,Z6944,Z864,Z864⟩,Z2065,(R u124 Z3296 124),Z5390⟩,⟨⟨(R u121 Z1274 121),(R (R Z7841 u64 64) u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u46 Z2362 46),Z3696,Z5718⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5764 u106 106) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1341,(R u46 Z2467 46),Z3806⟩,⟨⟨(R u68 Z373 68),Z6082,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u32 (R u24 Z1614 24) 32),(R u53 Z2760 53),Z4668⟩,⟨⟨(R u79 Z641 79),Z6542,(R u79 Z641 79),(R u79 Z641 79)⟩,Z1924,(R u124 Z3084 124),(R (R Z5204 u87 87) u120 120)⟩,⟨⟨(R u24 (R u4 Z976 4) 24),Z7182,(R u24 (R u4 Z976 4) 24),(R u24 (R u4 Z976 4) 24)⟩,(R u46 Z2154 46),Z3386,(R Z5538 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5812 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,(R u32 Z1400 32),(R u121 (R u117 Z2551 117) 121),Z3880⟩,⟨⟨(R Z461 u14 14),Z6182,(R Z461 u14 14),(R Z461 u14 14)⟩,(R Z1760 u106 106),(R u117 Z2843 117),(R Z5077 u86 86)⟩,⟨⟨(R u79 Z733 79),Z6634,(R u79 Z733 79),(R u79 Z733 79)⟩,Z1984,(R u57 (R u53 Z3123 53) 57),(R (R Z5269 u87 87) u106 106)⟩,⟨⟨(R u53 Z1038 53),(R Z7458 u111 111),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2241 u111 111),Z3471,(R Z5583 u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5848 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1479,Z2665,(R Z4275 u106 106)⟩,⟨⟨(R u4 Z548 4),Z6294,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1818,(R u121 Z2937 121),(R Z5129 u86 86)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z6792 u64 64),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,Z2033,(R Z3233 u64 64),(R (R Z5308 u87 87) u120 120)⟩,⟨⟨(R u32 (R u24 Z1196 24) 32),Z7706,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,(R (R Z2344 u110 110) u111 111),Z3593,Z5688⟩⟩,⟨⟨⟨(R u79 Z322 79),Z6002,(R u79 Z322 79),(R u79 Z322 79)⟩,(R u78 Z1545 78),(R u117 Z2738 117),(R Z4500 u120 120)⟩,⟨⟨(R u68 Z589 68),Z6378,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u68 Z1859 68),(R u57 Z3010 57),(R Z5157 u86 86)⟩,⟨⟨Z899,Z6986,Z899,Z899⟩,(R Z2079 u120 120),Z3331,(R Z5404 u120 120)⟩,⟨(R u121 Z1280 121),Z2403,Z3729,Z5726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5734 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1302,Z2412,Z3756⟩,⟨⟨(R u24 (R u4 Z340 4) 24),Z6030,(R u24 (R u4 Z340 4) 24),(R u24 (R u4 Z340 4) 24)⟩,(R u32 Z1557 32),(R u117 Z2743 117),Z4548⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z6422,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,(R u53 Z1874 53),(R u57 Z3015 57),(R Z5170 u86 86)⟩,⟨⟨(R Z915 u86 86),Z7047,(R Z915 u86 86),(R Z915 u86 86)⟩,(R u57 Z2086 57),Z3353,(R Z5468 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5772 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1373,Z2499,Z3835⟩,⟨⟨(R u1 Z392 1),Z6110,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1689 65),(R u117 Z2785 117),(R (R Z5057 u86 86) u87 87)⟩,⟨⟨(R u78 Z684 78),Z6570,(R u78 Z684 78),(R u78 Z684 78)⟩,(R u46 Z1942 46),(R u124 Z3095 124),(R (R Z5225 u87 87) u106 106)⟩,⟨⟨(R u24 (R u4 Z987 4) 24),Z7266,(R u24 (R u4 Z987 4) 24),(R u24 (R u4 Z987 4) 24)⟩,Z2207,Z3418,Z5552⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5821,(R u68 Z169 68),(R u68 Z169 68)⟩,(R u124 Z1436 124),Z2605,Z3886⟩,⟨⟨(R Z490 u106 106),Z6214,(R Z490 u106 106),(R Z490 u106 106)⟩,Z1765,(R u57 Z2914 57),(R Z5086 u86 86)⟩,⟨⟨(R u79 Z742 79),(R Z6662 u111 111),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2007,Z3158,(R (R Z5276 u87 87) u106 106)⟩,⟨⟨(R u24 Z1088 24),Z7477,(R u24 Z1088 24),(R u24 Z1088 24)⟩,(R Z2267 u60 60),Z3538,(R Z5664 u106 106)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5865 u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u32 Z1501 32),(R u124 Z2707 124),Z4380⟩,⟨⟨(R u4 Z560 4),Z6322,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u4 Z1831 4),(R u121 Z2945 121),(R (R Z5138 u86 86) u106 106)⟩,⟨⟨(R u65 Z840 65),(R Z6860 u111 111),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2050,Z3246,Z5356⟩,⟨⟨(R u57 Z1239 57),(R (R Z7731 u64 64) u111 111),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u46 Z2350 46),Z3635,(R Z5703 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5745,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1325,(R Z2425 u15 15),Z3786⟩,⟨⟨(R u4 Z347 4),Z6046,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1566,(R u117 Z2748 117),(R Z4567 u106 106)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z6510,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,(R u117 Z1905 117),(R u124 (R u121 Z3029 121) 124),(R Z5176 u86 86)⟩,⟨⟨(R Z964 u87 87),Z7080,(R Z964 u87 87),(R Z964 u87 87)⟩,(R u121 Z2123 121),Z3373,(R Z5490 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5785 u106 106) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1381,(R (R Z2503 u110 110) u111 111),Z3854⟩,⟨⟨(R u65 Z421 65),Z6134,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1700 65),(R u53 Z2810 53),(R (R Z5065 u86 86) u87 87)⟩,⟨⟨(R u78 Z692 78),Z6602,(R u78 Z692 78),(R u78 Z692 78)⟩,(R Z1972 u110 110),(R u124 Z3099 124),(R Z5249 u87 87)⟩,⟨⟨(R u68 Z1004 68),(R Z7385 u111 111),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2224,Z3425,(R Z5562 u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5828 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1464,Z2623,(R Z4128 u86 86)⟩,⟨⟨(R u79 Z526 79),Z6250,(R u79 Z526 79),(R u79 Z526 79)⟩,Z1788,(R u57 Z2927 57),(R Z5104 u86 86)⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z6682,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,(R Z2025 u111 111),(R Z3205 u110 110),(R (R Z5288 u87 87) u120 120)⟩,⟨⟨(R u24 Z1135 24),Z7582,(R u24 Z1135 24),(R u24 Z1135 24)⟩,(R u124 Z2278 124),Z3568,(R (R Z5668 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u78 Z269 78),Z5962,(R u78 Z269 78),(R u78 Z269 78)⟩,Z1507,(R u53 Z2725 53),Z4396⟩,⟨⟨(R u4 Z566 4),Z6342,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u4 Z1837 4),(R u57 Z2956 57),(R Z5143 u86 86)⟩,⟨⟨(R u65 Z851 65),(R (R Z6882 u64 64) u111 111),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2058,(R Z3263 u111 111),(R Z5369 u120 120)⟩,⟨⟨(R u121 Z1268 121),(R Z7807 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u46 Z2356 46),Z3689,(R (R Z5713 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5757 u106 106) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1337,Z2459,Z3799⟩,⟨⟨(R u68 Z361 68),Z6070,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u79 Z1598 79),(R u53 Z2754 53),Z4624⟩,⟨⟨(R u79 Z638 79),(R Z6530 u64 64),(R u79 Z638 79),(R u79 Z638 79)⟩,(R u117 Z1913 117),(R u121 Z3039 121),(R (R Z5188 u86 86) u120 120)⟩,⟨⟨(R Z969 u87 87),Z7132,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u46 Z2147 46),Z3382,Z5531⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5798 u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,Z1394,(R u121 (R u117 Z2538 117) 121),Z3873⟩,⟨⟨(R u65 Z428 65),(R Z6158 u111 111),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1734,(R u53 Z2820 53),(R (R Z5072 u86 86) u87 87)⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z6622,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,(R Z1976 u110 110),(R u57 (R u53 Z3110 53) 57),(R Z5263 u87 87)⟩,⟨⟨(R u68 Z1016 68),(R Z7441 u111 111),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2238 u111 111),Z3446,Z5571⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5839 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1474,Z2660,(R Z4198 u87 87)⟩,⟨⟨Z535,Z6266,Z535,Z535⟩,Z1814,(R u121 Z2933 121),(R (R Z5111 u86 86) u120 120)⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z6758,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,(R Z2029 u111 111),(R Z3209 u110 110),(R Z5296 u87 87)⟩,⟨⟨(R u24 Z1186 24),Z7699,(R u24 Z1186 24),(R u24 Z1186 24)⟩,(R u46 Z2304 46),Z3583,(R Z5683 u120 120)⟩⟩,⟨⟨⟨(R Z303 u15 15),Z5978,(R Z303 u15 15),(R Z303 u15 15)⟩,(R u32 Z1515 32),(R u53 Z2735 53),(R Z4476 u106 106)⟩,⟨⟨(R u68 Z581 68),Z6362,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u68 Z1853 68),(R u121 Z2977 121),(R (R (R Z5153 u86 86) u106 106) u120 120)⟩,⟨⟨Z882,(R Z6945 u64 64),Z882,Z882⟩,Z2067,(R u124 Z3302 124),(R Z5393 u120 120)⟩,⟨(R u121 Z1276 121),(R u46 Z2365 46),Z3719,(R Z5721 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5766 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1349,(R u46 Z2469 46),Z3823⟩,⟨⟨(R u68 Z378 68),(R Z6090 u111 111),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u32 (R u24 Z1617 24) 32),(R u53 Z2761 53),(R Z4713 u120 120)⟩,⟨⟨(R u78 Z679 78),Z6550,(R u78 Z679 78),(R u78 Z679 78)⟩,(R u46 Z1926 46),(R u124 Z3086 124),(R Z5208 u87 87)⟩,⟨⟨(R u4 Z980 4),Z7191,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2189,Z3412,(R Z5546 u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5813 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,(R u32 Z1406 32),Z2576,Z3881⟩,⟨⟨(R Z462 u14 14),Z6194,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1761,(R u117 Z2844 117),(R (R Z5078 u86 86) u106 106)⟩,⟨⟨(R u79 Z734 79),(R Z6642 u111 111),(R u79 Z734 79),(R u79 Z734 79)⟩,Z1986,(R u121 (R u117 Z3136 117) 121),(R (R Z5270 u87 87) u106 106)⟩,⟨⟨(R u117 Z1067 117),Z7459,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2242,Z3472,Z5655⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5849 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1496,Z2666,Z4288⟩,⟨⟨(R u4 Z551 4),Z6298,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u4 Z1822 4),(R u121 Z2939 121),(R Z5130 u86 86)⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z6832,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,Z2038,(R Z3234 u64 64),(R (R Z5309 u87 87) u120 120)⟩,⟨⟨(R u32 (R u24 Z1197 24) 32),Z7712,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,(R (R Z2345 u110 110) u111 111),Z3594,(R Z5689 u120 120)⟩⟩,⟨⟨⟨(R Z330 u87 87),Z6006,(R Z330 u87 87),(R Z330 u87 87)⟩,(R (R Z1548 u86 86) u96 96),(R u117 Z2739 117),Z4508⟩,⟨⟨(R u68 Z590 68),Z6382,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u68 Z1860 68),(R u57 Z3011 57),(R Z5158 u86 86)⟩,⟨⟨Z905,(R Z6991 u64 64),Z905,Z905⟩,(R Z2080 u120 120),Z3335,(R Z5413 u120 120)⟩,⟨Z1282,Z2404,Z3732,Z5727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15561 ok15561)
