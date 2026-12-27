import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s20300 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144016568860000314) (lf 90117) (lf 90117)) (node (lf 1062946280693907620) (lf 1022425978875985968) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14832787653) (lf 2007269)) (node (node (lf 13892837521) (lf 837765192095285294) (lf 13892837521) (lf 13892837521)) (node (lf 66524279136309) (lf 104457765601300) (lf 66524279136309) (lf 66524279136309)) (lf 14832853197) (lf 14093884496544902398014)) (node (node (lf 12416393367) (lf 9298194943326812946490) (lf 12416393367) (lf 12416393367)) (node (lf 466993) (lf 7969741125347505913888) (lf 466993) (lf 466993)) (lf 13282128667113555558440) (lf 3473719)) (node (node (lf 8412490009117514285188) (lf 127558583386132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14698520779) (lf 1958095) (lf 3252619))) (node (node (node (lf 1597603) (lf 17046741118) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 1022424880303865918) (lf 11745452199) (lf 11745452199)) (lf 103367511432038939215052822) (lf 16712130775)) (node (node (lf 5436088337) (lf 1135006070465806388) (lf 5436088337) (lf 5436088337)) (node (lf 1126004372998078634) (lf 828744798566563862) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 69825364418591) (lf 17249050873)) (node (node (lf 14765260940) (lf 119861129461846) (lf 14765260940) (lf 14765260940)) (node (lf 125907840311491) (lf 8560289137286418513952) (lf 125907840311491) (lf 125907840311491)) (lf 893027) (lf 3227975)) (node (node (lf 126455515504802) (lf 124805710135322) (lf 126455515504802) (lf 126455515504802)) (lf 130306155323533) (lf 17248886961) (lf 3383707))) (node (node (node (lf 335897) (lf 125354929586206) (lf 335897) (lf 335897)) (node (lf 797232803100295312) (lf 1044959921408114758) (lf 797232803100295312) (lf 797232803100295312)) (lf 9076798002144061472918) (lf 136905775325369)) (node (node (lf 12013723795) (lf 9372080995515052818484) (lf 12013723795) (lf 12013723795)) (node (lf 4228341815) (lf 7010555464011580047382) (lf 4228341815) (lf 4228341815)) (lf 827491) (lf 3178773)) (node (node (lf 14966595743) (lf 138555109113976) (lf 14966595743) (lf 14966595743)) (node (lf 963883583378350274) (lf 1153029267886997542) (lf 963883583378350274) (lf 963883583378350274)) (lf 2056431) (lf 3211609)) (node (node (lf 11879653541) (lf 1022425977802244128) (lf 11879653541) (lf 11879653541)) (lf 14027448519) (lf 811059) (lf 1035922481221517356))) (node (node (node (lf 11476770955) (lf 9371783753541599313964) (lf 11476770955) (lf 11476770955)) (node (lf 101167217918116) (lf 140754334580840) (lf 101167217918116) (lf 101167217918116)) (lf 52233044189211) (lf 1040507)) (node (node (lf 86871620378770) (lf 1117018059967332406) (lf 86871620378770) (lf 86871620378770)) (node (lf 69823216672815) (lf 990879885126008858) (lf 69823216672815) (lf 69823216672815)) (lf 9003074083391570215076) (lf 3178789)) (node (node (lf 11476983971) (lf 1022439170599796748) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 7969885253729721565240) (lf 13490512069) (lf 13490512069)) (lf 1941709) (lf 3457381)) (node (node (lf 11745452171) (lf 1044959919126413348) (lf 11745452171) (lf 11745452171)) (lf 14027432137) (lf 1859763) (lf 1116991672560844852)))) (node (node (node (node (lf 155659) (lf 13825515598) (lf 155659) (lf 155659)) (node (lf 1062946280693858444) (lf 140752723509296) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 120960776290500) (lf 8523817079)) (node (node (lf 13892968587) (lf 9297996778346138517550) (lf 13892968587) (lf 13892968587)) (node (lf 94300641405253634983526424) (lf 999887084514967572) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1810637) (lf 141304358953183)) (node (node (lf 14564139161) (lf 125358016593996) (lf 14564139161) (lf 14564139161)) (node (lf 1597507) (lf 7010591498306157215776) (lf 1597507) (lf 1597507)) (lf 136904835916005) (lf 3309881)) (node (node (lf 1368103) (lf 1022405086409916438) (lf 1368103) (lf 1368103)) (lf 13893197963) (lf 16040911023) (lf 3449251))) (node (node (node (lf 303109) (lf 1144040758115811430) (lf 303109) (lf 303109)) (node (lf 16040583343) (lf 1044959920871243838) (lf 16040583343) (lf 16040583343)) (lf 122610110881991) (lf 2039929)) (node (node (lf 1450129) (lf 9371783757939645825076) (lf 1450129) (lf 1450129)) (node (lf 1126004372998078634) (lf 140747554897942) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 140202699612367) (lf 3449251)) (node (node (lf 52229017165851) (lf 139652339056726) (lf 52229017165851) (lf 52229017165851)) (node (lf 8412634141899923931268) (lf 1153012775078117412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 909387) (lf 3440975)) (node (node (lf 3825541159) (lf 124807723647002) (lf 3825541159) (lf 3825541159)) (lf 8707854109071898132676) (lf 1153052362330144944) (lf 3506559))) (node (node (node (lf 1384581) (lf 9371729710346070769708) (lf 1384581) (lf 1384581)) (node (lf 12550840499) (lf 1022438075651555408) (lf 12550840499) (lf 12550840499)) (lf 12691900403601495359512) (lf 141303956185305)) (node (node (lf 1243006692703223812) (lf 12482723894) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4228309039) (lf 1153022669743390742) (lf 4228309039) (lf 4228309039)) (lf 1859779) (lf 3293461)) (node (node (lf 122608365592727) (lf 9372081023002843512934) (lf 122608365592727) (lf 122608365592727)) (node (lf 1035945575865442498) (lf 8191210149419573297200) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1859755) (lf 3342681)) (node (node (lf 15637815465) (lf 1044959918857977888) (lf 15637815465) (lf 15637815465)) (lf 14966972615) (lf 2056437) (lf 837765197128482862))) (node (node (node (lf 9887652990688889487364) (lf 8486466138791496826924) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134152566751396) (lf 8191075021639542636556) (lf 134152566751396) (lf 134152566751396)) (lf 122610379350227) (lf 2089211)) (node (node (lf 117658348609682) (lf 113262180548666) (lf 117658348609682) (lf 117658348609682)) (node (lf 140200551866527) (lf 855785088431357978) (lf 140200551866527) (lf 140200551866527)) (lf 108203214782563847118798886) (lf 3326245)) (node (node (lf 55528894341157) (lf 124804636262420) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 1153043562746331192) (lf 14027399365) (lf 14027399365)) (lf 15906676909) (lf 3260777)) (node (node (lf 3288703013) (lf 1022418281623388198) (lf 3288703013) (lf 3288703013)) (lf 6107619411) (lf 8389599349) (lf 1089590)))) (node (node (node (node (lf 1204357) (lf 14630821978) (lf 1204357) (lf 1204357)) (node (lf 11142328850567662002218) (lf 1022425979412856888) (lf 11142328850567662002218) (lf 11142328850567662002218)) (lf 134155184308420) (lf 8523800679)) (node (node (lf 113261375783050) (lf 117659421818926) (lf 113261375783050) (lf 113261375783050)) (node (lf 136351858458792) (lf 855780690384781332) (lf 136351858458792) (lf 136351858458792)) (lf 52232909938767) (lf 140204310257855)) (node (node (lf 10404224882845061103626) (lf 117661569302606) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13624729795) (lf 1153025968949411872) (lf 13624729795) (lf 13624729795)) (lf 16712016101) (lf 3506491)) (node (node (lf 88859811120682653817520134) (lf 1022425977131155478) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1679437) (lf 17248936145) (lf 3219847))) (node (node (node (lf 1613957) (lf 98966650126366) (lf 1613957) (lf 1613957)) (node (lf 3288719377) (lf 1022435875822960708) (lf 3288719377) (lf 3288719377)) (lf 119311441649815) (lf 13872496543863466164280)) (node (node (lf 14026940557) (lf 119858847760436) (lf 14026940557) (lf 14026940557)) (node (lf 3959857197) (lf 7969714098252183502870) (lf 3959857197) (lf 3959857197)) (lf 122609976598687) (lf 3178761)) (node (node (lf 34636696870935) (lf 139652607492186) (lf 34636696870935) (lf 34636696870935)) (node (lf 56630687948871) (lf 7305766427282834440228) (lf 56630687948871) (lf 56630687948871)) (lf 614443) (lf 3342673)) (node (node (lf 7046766629) (lf 124809468690458) (lf 7046766629) (lf 7046766629)) (lf 1695823) (lf 1153051262549885104) (lf 1035914784640122910))) (node (node (node (lf 1646737) (lf 9297969755648862617644) (lf 1646737) (lf 1646737)) (node (lf 12550824083) (lf 140754334384208) (lf 12550824083) (lf 12550824083)) (lf 16711885015) (lf 9445854497302812360920)) (node (node (lf 1237015) (lf 13825065014) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 1153025968278323222) (lf 8523341871) (lf 8523341871)) (lf 107598678076773038304280644) (lf 3227927)) (node (node (lf 2214846481) (lf 1022405085738827788) (lf 2214846481) (lf 2214846481)) (node (lf 5973286983) (lf 1153030368069730352) (lf 5973286983) (lf 5973286983)) (lf 9224444023323630321834) (lf 3473755)) (node (node (lf 3959791659) (lf 1022413883442593828) (lf 3959791659) (lf 3959791659)) (lf 1513254010252525640) (lf 2056439) (lf 1135002772535476270))) (node (node (node (lf 11610988683) (lf 126455380754476) (lf 11610988683) (lf 11610988683)) (node (lf 31339772698647) (lf 1153022669072302092) (lf 31339772698647) (lf 31339772698647)) (lf 1126021967399051474) (lf 8389566557)) (node (node (lf 3825410071) (lf 125356808634426) (lf 3825410071) (lf 3825410071)) (node (lf 139650796044446) (lf 1044939574134423578) (lf 139650796044446) (lf 139650796044446)) (lf 9076870068535266394278) (lf 3309863)) (node (node (lf 88255274414894044227608580) (lf 124805710135316) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638077641) (lf 1153043564356943952) (lf 15638077641) (lf 15638077641)) (lf 8523735143) (lf 3441003)) (node (node (lf 97318390292645) (lf 1022425978204897318) (lf 97318390292645) (lf 97318390292645)) (lf 1728707) (lf 8389566517) (lf 918836587491065914)))) (node (node (node (node (lf 1335435) (lf 15436128358) (lf 1335435) (lf 1335435)) (node (lf 105015240155303) (lf 1044959920468590648) (lf 105015240155303) (lf 105015240155303)) (lf 48934106488855) (lf 7986798647)) (node (node (lf 2214731789) (lf 139649654702126) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 891817184522125332) (lf 1531963) (lf 1531963)) (lf 52232909873183) (lf 9445881521099197104318)) (node (node (lf 14765260940) (lf 9298140911126400680014) (lf 14765260940) (lf 14765260940)) (node (lf 1613893) (lf 8191291205416773091360) (lf 1613893) (lf 1613893)) (lf 16712016073) (lf 3195205)) (node (node (lf 95668787273890) (lf 1044959918186889238) (lf 95668787273890) (lf 95668787273890)) (lf 121509793849485) (lf 17248919761) (lf 3441021))) (node (node (node (lf 139271) (lf 9297996769550045495326) (lf 139271) (lf 139271)) (node (lf 11879702697) (lf 140754334285892) (lf 11879702697) (lf 11879702697)) (lf 9076798002144061571270) (lf 141303956299993)) (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (node (lf 1024053) (lf 7010501420816051503126) (lf 1024053) (lf 1024053)) (lf 1004422578034032798) (lf 3326217)) (node (node (lf 10805829783) (lf 138553766936676) (lf 10805829783) (lf 10805829783)) (node (lf 127008023060679) (lf 7231952430489609371686) (lf 127008023060679) (lf 127008023060679)) (lf 2056429) (lf 3473751)) (node (node (lf 11342766245) (lf 1022413883174158368) (lf 11342766245) (lf 11342766245)) (lf 114912858300615) (lf 958515) (lf 837764097616855084))) (node (node (node (lf 900812294652559492) (lf 1135001672419295276) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 3825639445) (lf 140754334482524) (lf 3825639445) (lf 3825639445)) (lf 16711885001) (lf 9445854497302006923448)) (node (node (lf 84023517438318590189256710) (lf 15301640246) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576082975) (lf 8560289131788860375062) (lf 34638576082975) (lf 34638576082975)) (lf 9003074085041039229124) (lf 3162395)) (node (node (lf 88521290481808) (lf 1022418279878557708) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028805) (lf 1153043562209460272) (lf 7047028805) (lf 7047028805)) (lf 8389501005) (lf 3342685)) (node (node (lf 12550774955) (lf 1022425978070679588) (lf 12550774955) (lf 12550774955)) (lf 1513254010118275088) (lf 2056419) (lf 918833288956182580))) (node (node (node (lf 13758505101) (lf 9298185928430976794668) (lf 13758505101) (lf 13758505101)) (node (lf 93696104730989123407757334) (lf 8191291194421656813580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1810525) (lf 1139548161054703836)) (node (node (lf 5972893717) (lf 139650460008506) (lf 5972893717) (lf 5972893717)) (node (lf 516129) (lf 6493992592248802672672) (lf 516129) (lf 516129)) (lf 1908841) (lf 3424565)) (node (node (lf 125906229436579) (lf 124807857881108) (lf 125906229436579) (lf 125906229436579)) (lf 6107537483) (lf 8523735087) (lf 3359091)) (node (node (lf 130304007577765) (lf 1044959919260631078) (lf 130304007577765) (lf 130304007577765)) (lf 14430134419) (lf 16712114357) (lf 12482723847))))) (node (node (node (node (node (lf 155653) (lf 13691297868) (lf 155653) (lf 155653)) (node (lf 8707655931444491223180) (lf 1022431476434206768) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14832836805) (lf 16443547829)) (node (node (lf 13892968593) (lf 11677384750) (lf 13892968593) (lf 13892968593)) (node (lf 8120639543) (lf 738678302235164692) (lf 8120639543) (lf 8120639543)) (lf 16980353243) (lf 14093884496544365527102)) (node (node (lf 14563877015) (lf 9372080998813587701818) (lf 14563877015) (lf 14563877015)) (node (lf 466977) (lf 8191102054232423186464) (lf 466977) (lf 466977)) (lf 13282196222757367775272) (lf 3522871)) (node (node (lf 8412526037914533249156) (lf 17181728788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13758980235) (lf 1958063) (lf 3375481))) (node (node (node (lf 873787397950750852) (lf 1135032459349426276) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12819226795) (lf 1022431477373730878) (lf 12819226795) (lf 12819226795)) (lf 103367511432038389123694614) (lf 17114783975)) (node (node (lf 5436219409) (lf 102266661453876) (lf 5436219409) (lf 5436219409)) (node (lf 137451705688242) (lf 855766396733440022) (lf 137451705688242) (lf 137451705688242)) (lf 122610245099727) (lf 141304291885304)) (node (node (lf 1302559) (lf 9298140915524447191126) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 1153043561135718432) (lf 15369543875) (lf 15369543875)) (lf 893003) (lf 3293511)) (node (node (lf 1384489) (lf 124806381305882) (lf 1384489) (lf 1384489)) (lf 121509793800333) (lf 15638077617) (lf 3408255))) (node (node (node (lf 79791760605869320014184452) (lf 138549069316126) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1466419) (lf 140752723689542) (lf 1466419) (lf 1466419)) (lf 9076798001593970114710) (lf 141303956283609)) (node (node (lf 14161207443) (lf 918836583665713206) (lf 14161207443) (lf 14161207443)) (node (lf 4228341807) (lf 1153018271696814102) (lf 4228341807) (lf 4228341807)) (lf 843875) (lf 3195157)) (node (node (lf 122608365609119) (lf 139654620758136) (lf 122608365609119) (lf 122608365609119)) (node (lf 1035941177416278210) (lf 8191183127821809025072) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1958091) (lf 3227993)) (node (node (lf 12416524453) (lf 1022431475360464928) (lf 12416524453) (lf 12416524453)) (lf 14966989007) (lf 679987) (lf 1135001673023848492))) (node (node (node (lf 13624254603) (lf 112161729380396) (lf 13624254603) (lf 13624254603)) (node (lf 1098979476296319140) (lf 738667307118788620) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 104576584825608357357961290) (lf 1007707)) (node (node (lf 963857191877664914) (lf 1117019159478976566) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 69823216672799) (lf 999887084514967578) (lf 69823216672799) (lf 69823216672799)) (lf 1892455) (lf 3195173)) (node (node (lf 12013854883) (lf 1044959917515800588) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 1153030368606601272) (lf 14027399367) (lf 14027399367)) (lf 1941677) (lf 3359079)) (node (node (lf 12550758563) (lf 140752723410980) (lf 12550758563) (lf 12550758563)) (lf 14027432081) (lf 1728691) (lf 1135006071070359604)))) (node (node (node (node (lf 286731) (lf 1035941172919189582) (lf 286731) (lf 286731)) (node (lf 1433647) (lf 140754334122032) (lf 1433647) (lf 1433647)) (lf 134155184308434) (lf 8121147495)) (node (node (lf 13892968607) (lf 7896134300734210031662) (lf 13892968607) (lf 13892968607)) (node (lf 136901614280873) (lf 792723697592205332) (lf 136901614280873) (lf 136901614280873)) (lf 2072797) (lf 141304358953151)) (node (node (lf 50031738740763) (lf 126457528238156) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 8191183119025716002848) (lf 4765294659) (lf 4765294659)) (lf 16712016103) (lf 3391803)) (node (node (lf 56628540203047) (lf 1022413882503069718) (lf 56628540203047) (lf 56628540203047)) (lf 14698504387) (lf 17114718415) (lf 3473785))) (node (node (node (lf 565253) (lf 1135043454465704056) (lf 565253) (lf 565253)) (node (lf 8781505959783715651750) (lf 140754334236734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 135804653084887) (lf 66528305946681)) (node (node (lf 1712273) (lf 112162266251316) (lf 1712273) (lf 1712273)) (node (lf 483381) (lf 6789122477532624715798) (lf 483381) (lf 483381)) (lf 122610245034143) (lf 3482023)) (node (node (lf 34636831121431) (lf 9372081014206750490710) (lf 34636831121431) (lf 34636831121431)) (node (lf 1630279) (lf 6789194542823244169252) (lf 1630279) (lf 1630279)) (lf 909355) (lf 3457359)) (node (node (lf 7046766631) (lf 124807857881114) (lf 7046766631) (lf 7046766631)) (lf 8707800064226900869260) (lf 1071986469257216176) (lf 3539327))) (node (node (node (lf 1646725) (lf 6862999537914772619308) (lf 1646725) (lf 1646725)) (node (lf 12148170915) (lf 1022439175163199568) (lf 12148170915) (lf 12148170915)) (lf 12691900403601495359512) (lf 141303956185273)) (node (node (lf 10182836929063844724740) (lf 1026922976333217846) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4228309023) (lf 7305766419586253045782) (lf 4228309023) (lf 4228309023)) (lf 1859747) (lf 3326229)) (node (node (lf 14966841503) (lf 9372081032898448162936) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 8560145030894435418160) (lf 1646665) (lf 1646665)) (lf 2056395) (lf 3359067)) (node (node (lf 15637881001) (lf 140752723378208) (lf 15637881001) (lf 15637881001)) (lf 16040845519) (lf 2007267) (lf 918829990421299246))) (node (node (node (lf 9887797105876965343236) (lf 119858310889516) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134152768102564) (lf 8191093036038052151308) (lf 134152768102564) (lf 134152768102564)) (lf 122610379350219) (lf 2056411)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (node (lf 140200551768223) (lf 140749836845082) (lf 140200551768223) (lf 140200551768223)) (lf 108203214782563297027211302) (lf 3162407)) (node (node (lf 88253503491431971867082756) (lf 15233925140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 8191345265104976052286) (lf 14564270277) (lf 14564270277)) (lf 16980484301) (lf 3342697)) (node (node (lf 26941055082509) (lf 1022421580158320678) (lf 26941055082509) (lf 26941055082509)) (lf 6107586579) (lf 8121131109) (lf 126452763508790)))) (node (node (node (node (lf 1335429) (lf 15301640197) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852390) (lf 1022431476971077688) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1761367) (lf 8523800663)) (node (node (lf 113261375897744) (lf 9298122879135705120814) (lf 113261375897744) (lf 113261375897744)) (node (lf 136351858458776) (lf 1044931877552914452) (lf 136351858458776) (lf 136351858458776)) (lf 69825364451415) (lf 9445881521099734106334)) (node (node (lf 10404368998033136959498) (lf 8412679181188222074958) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161600707) (lf 8191237162221244547104) (lf 14161600707) (lf 14161600707)) (lf 15638241481) (lf 3522875)) (node (node (lf 88859811120685952419553286) (lf 1022435872735952918) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 44535388872717) (lf 17248936113) (lf 3375485))) (node (node (node (lf 188423) (lf 9297969747952281223198) (lf 188423) (lf 188423)) (node (lf 3288702993) (lf 1022439174357893188) (lf 3288702993) (lf 3288702993)) (lf 135804250415255) (lf 13872496543863466033208)) (node (node (lf 11879587985) (lf 125356405981236) (lf 11879587985) (lf 11879587985)) (node (lf 8389091381) (lf 8117288050842128351254) (lf 8389091381) (lf 8389091381)) (lf 140202699579551) (lf 3211529)) (node (node (lf 52228882915351) (lf 8486529214475047567450) (lf 52228882915351) (lf 52228882915351)) (node (lf 98530627489893313900199942) (lf 7010555472807673069606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 109412288176133264657432618) (lf 3359063)) (node (node (lf 3825606697) (lf 127558583386138) (lf 3825606697) (lf 3825606697)) (lf 52232238784583) (lf 974965) (lf 783720902088310828))) (node (node (node (lf 1384601) (lf 9371756731943835041836) (lf 1384601) (lf 1384601)) (node (lf 837768498751226002) (lf 1022439175700070488) (lf 837768498751226002) (lf 837768498751226002)) (lf 14564384921) (lf 9445854497302812360888)) (node (node (lf 47832447000599) (lf 14362001462) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341855) (lf 8191237156723686408214) (lf 8523341855) (lf 8523341855)) (lf 107598678076773038304280612) (lf 3277079)) (node (node (lf 1297054836638023696) (lf 1022407284762116108) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 7047028807) (lf 8191291214212866113584) (lf 7047028807) (lf 7047028807)) (lf 1941613) (lf 3490139)) (node (node (lf 3959808043) (lf 1022418281489170468) (lf 3959808043) (lf 3959808043)) (lf 12396576851988690042896) (lf 2023651) (lf 1144009971790233646))) (node (node (node (lf 13758472331) (lf 136350985551916) (lf 13758472331) (lf 13758472331)) (node (lf 34638307581975) (lf 7305766414088694906892) (lf 34638307581975) (lf 34638307581975)) (lf 1126021967399051466) (lf 14020088513050675347548)) (node (node (lf 5972893719) (lf 126456320278586) (lf 5972893719) (lf 5972893719)) (node (lf 139650795946142) (lf 999920069864292378) (lf 139650795946142) (lf 139650795946142)) (lf 8781695141208057757862) (lf 3326247)) (node (node (lf 99517145063587) (lf 124806381305876) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638143177) (lf 1153043565162250332) (lf 15638143177) (lf 15638143177)) (lf 7449927759) (lf 3457387)) (node (node (lf 97318390292621) (lf 1022431475763118118) (lf 97318390292621) (lf 97318390292621)) (lf 1728659) (lf 7852564533) (lf 981886982274367546)))) (node (node (node (node (lf 1597579) (lf 16644087928) (lf 1597579) (lf 1597579)) (node (lf 11879702695) (lf 140749837197368) (lf 11879702695) (lf 11879702695)) (lf 52232641372183) (lf 7986667575)) (node (node (lf 3288473613) (lf 9372080992216517935150) (lf 3288473613) (lf 3288473613)) (node (lf 4228341787) (lf 1044939574134423572) (lf 4228341787) (lf 4228341787)) (lf 69825364451359) (lf 9408965512754617893054)) (node (node (lf 1802400) (lf 138552290541646) (lf 1802400) (lf 1802400)) (node (lf 11953832472922519257092) (lf 8191327234213792120864) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16712016041) (lf 3342661)) (node (node (lf 1035923583082487970) (lf 140754333909014) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 121510062301381) (lf 17248919729) (lf 3473789))) (node (node (node (lf 204817) (lf 8486430102297896402974) (lf 204817) (lf 204817)) (node (lf 11879702673) (lf 1022431477910601798) (lf 11879702673) (lf 11879702673)) (lf 8191327264458147414166) (lf 141303956299961)) (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (node (lf 1024045) (lf 8191093041535610290198) (lf 1024045) (lf 1024045)) (lf 1144036915530088606) (lf 3195149)) (node (node (lf 105014166282391) (lf 139653278580836) (lf 105014166282391) (lf 105014166282391)) (node (lf 118211393151171) (lf 8560118003799113007142) (lf 118211393151171) (lf 118211393151171)) (lf 1941707) (lf 3490135)) (node (node (lf 11879653543) (lf 1022418281220735008) (lf 11879653543) (lf 11879653543)) (lf 122609573945547) (lf 974947) (lf 918828890909671468))) (node (node (node (lf 1138699) (lf 102266124582956) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 1044959923018727518) (lf 31339638464533) (lf 31339638464533)) (lf 16711884953) (lf 9445854496202495295672)) (node (node (lf 84023517546404981246148614) (lf 15435874358) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823216705583) (lf 1153043560464629782) (lf 69823216705583) (lf 69823216705583)) (lf 9003074085041039229092) (lf 3211553)) (node (node (lf 2617548835) (lf 1022424876948422668) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 1153049059767681072) (lf 5973352521) (lf 5973352521)) (lf 8389500973) (lf 3318163)) (node (node (lf 11611234443) (lf 1022431475628900388) (lf 11611234443) (lf 11611234443)) (lf 14027448525) (lf 2056403) (lf 12080685108))) (node (node (node (lf 13758734477) (lf 9298276000423524368428) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730988573316399126) (lf 720658405899026452) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 68725718605901) (lf 2089087)) (node (node (lf 3825475609) (lf 8486529196882861523002) (lf 3825475609) (lf 3825475609)) (node (lf 4228325425) (lf 7969732118148251156512) (lf 4228325425) (lf 4228325425)) (lf 66527500755045) (lf 3359031)) (node (node (lf 99517413531813) (lf 124808529051668) (lf 99517413531813) (lf 99517413531813)) (lf 6107553867) (lf 7449731119) (lf 3391859)) (node (node (lf 130304007577741) (lf 140752723427366) (lf 130304007577741) (lf 130304007577741)) (lf 14698569923) (lf 16980549861) (lf 1026922978548154426))))) (node (node (node (node (node (lf 548869) (lf 1026932874152804428) (lf 548869) (lf 548869)) (node (lf 1062946280693907596) (lf 1022439173015715888) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 16443482309) (lf 2007221)) (node (node (lf 11745353867) (lf 1035923578652377134) (lf 11745353867) (lf 11745353867)) (node (lf 66524279136281) (lf 747685501624123412) (lf 66524279136281) (lf 66524279136281)) (lf 1810651) (lf 115457101795695841518534718)) (node (node (lf 12416458905) (lf 117661435084876) (lf 12416458905) (lf 12416458905)) (node (lf 401441) (lf 8191147090228696973344) (lf 401441) (lf 401441)) (lf 13282196222757233557544) (lf 3178809)) (node (node (lf 8412526040113556504708) (lf 17181925396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13893198019) (lf 17114718439) (lf 3408249))) (node (node (node (lf 106501) (lf 1144039658604183652) (lf 106501) (lf 106501)) (node (lf 12819226791) (lf 1022439173955239998) (lf 12819226791) (lf 12819226791)) (lf 122610110882003) (lf 17114783959)) (node (node (lf 1187981) (lf 8412553066105004310580) (lf 1187981) (lf 1187981)) (node (lf 137451705688234) (lf 990874387567820822) (lf 137451705688234) (lf 137451705688234)) (lf 140202699612375) (lf 3195139)) (node (node (lf 18144022454295) (lf 126458199326806) (lf 18144022454295) (lf 18144022454295)) (node (lf 15369576645) (lf 6789149506826970382372) (lf 15369576645) (lf 15369576645)) (lf 892971) (lf 3342663)) (node (node (lf 2751782949) (lf 124806918242330) (lf 2751782949) (lf 2751782949)) (lf 130305886822541) (lf 17248690353) (lf 3441023))) (node (node (node (lf 1187973) (lf 139648580960286) (lf 1187973) (lf 1187973)) (node (lf 3691421747) (lf 140754334302278) (lf 3691421747) (lf 3691421747)) (lf 1777753) (lf 141303956283577)) (node (node (lf 115460667523219) (lf 927843783054671926) (lf 115460667523219) (lf 115460667523219)) (node (lf 4228341791) (lf 7010591492808599076886) (lf 4228341791) (lf 4228341791)) (lf 1876195) (lf 3227925)) (node (node (lf 12819095703) (lf 139654889193596) (lf 12819095703) (lf 12819095703)) (node (lf 1035945575462789314) (lf 1153022671488221232) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1958059) (lf 3277145)) (node (node (lf 15637749925) (lf 1022435873407041568) (lf 15637749925) (lf 15637749925)) (lf 16040730831) (lf 111830139851395718072385586) (lf 810743599364210734))) (node (node (node (lf 1400971) (lf 113261241024556) (lf 1400971) (lf 1400971)) (node (lf 134152768102578) (lf 855760899175251980) (lf 134152768102578) (lf 134152768102578)) (lf 104576584825608357357895706) (lf 1007675)) (node (node (lf 117657945956498) (lf 1144052852273938486) (lf 117657945956498) (lf 117657945956498)) (node (lf 105015911243935) (lf 140748226035738) (lf 105015911243935) (lf 105015911243935)) (lf 57731273252903) (lf 3260709)) (node (node (lf 8338730055520019054755) (lf 140752723214348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 1153035866164822072) (lf 14564270279) (lf 14564270279)) (lf 16980484325) (lf 3457383)) (node (node (lf 12550758539) (lf 140754334023716) (lf 12550758539) (lf 12550758539)) (lf 941365585509941392) (lf 9224480056518695862450) (lf 1144013270325116980)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362386518) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994343) (lf 855785090914435128) (lf 34637904994343) (lf 34637904994343)) (lf 134154915823812) (lf 8121147479)) (node (node (lf 95668115996810) (lf 113261375242286) (lf 95668115996810) (lf 95668115996810)) (node (lf 136901614280857) (lf 855774093314916372) (lf 136901614280857) (lf 136901614280857)) (lf 16980353229) (lf 141304358756543)) (node (node (lf 50031738707987) (lf 138552156323916) (lf 50031738707987) (lf 50031738707987)) (node (lf 13356277955) (lf 1153022670414479392) (lf 13356277955) (lf 13356277955)) (lf 15638257865) (lf 3440955)) (node (node (lf 88858040197222780681601030) (lf 828744801452490774) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14698504331) (lf 17114718383) (lf 3506553))) (node (node (node (lf 1155205) (lf 94568603549726) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 1022425980218163268) (lf 1450033) (lf 1450033)) (lf 122610110881943) (lf 66527500640313)) (node (node (lf 10805715085) (lf 113261777895476) (lf 10805715085) (lf 10805715085)) (node (lf 483373) (lf 7010483406417541988374) (lf 483373) (lf 483373)) (lf 140202699612319) (lf 3514795)) (node (node (lf 52229017165847) (lf 125358956118106) (lf 52229017165847) (lf 52229017165847)) (node (lf 47834058006599) (lf 8191147092427720228900) (lf 47834058006599) (lf 47834058006599)) (lf 811083) (lf 3244369)) (node (node (lf 3288670245) (lf 124808529051674) (lf 3288670245) (lf 3288670245)) (lf 8707854109071898132620) (lf 1153052362329948336) (lf 837756401035460638))) (node (node (node (lf 1253521) (lf 98967589650476) (lf 1253521) (lf 1253521)) (node (lf 12148170899) (lf 1130525566220091472) (lf 12148170899) (lf 12148170899)) (lf 1549304248486395928) (lf 141303956054201)) (node (node (lf 1243022085866012676) (lf 1135009369000722486) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8523341879) (lf 8191210135125922136086) (lf 8523341879) (lf 8523341879)) (lf 1876069) (lf 3162391)) (node (node (lf 999903581619609750) (lf 124803965157388) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4899528773) (lf 1153025970023153712) (lf 4899528773) (lf 4899528773)) (lf 2056363) (lf 3391835)) (node (node (lf 1400875) (lf 140754333990944) (lf 1400875) (lf 1400875)) (lf 8781650092566125297862) (lf 2007251) (lf 927837189676056622))) (node (node (node (lf 81000834017446539126980612) (lf 9298140892434703007788) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638441930791) (lf 8191147079233580695564) (lf 34638441930791) (lf 34638441930791)) (lf 122610245066955) (lf 2056379)) (node (node (lf 1677910037) (lf 9150548933142830039098) (lf 1677910037) (lf 1677910037)) (node (lf 105015844126878) (lf 891817184522125338) (lf 105015844126878) (lf 105015844126878)) (lf 131407143297191) (lf 3211559)) (node (node (lf 88255274378863047984037892) (lf 124805307432980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 1153042463637340222) (lf 15638012101) (lf 15638012101)) (lf 16980484269) (lf 3359083)) (node (node (lf 3288702989) (lf 1130507971215212582) (lf 3288702989) (lf 3288702989)) (lf 1761491) (lf 8121131061) (lf 138547391594550)))) (node (node (node (node (lf 1597573) (lf 15301910628) (lf 1597573) (lf 1597573)) (node (lf 97318524510375) (lf 1022435875017654328) (lf 97318524510375) (lf 97318524510375)) (lf 52232775721031) (lf 8523800631)) (node (node (lf 113261375897738) (lf 119858445107246) (lf 113261375897738) (lf 113261375897738)) (node (lf 136351858360472) (lf 140749299908628) (lf 136351858360472) (lf 136351858360472)) (lf 52232909938719) (lf 9445881521099734106302)) (node (node (lf 14832377997) (lf 9298122896727891165262) (lf 14832377997) (lf 14832377997)) (node (lf 14161633475) (lf 8191246169420499304480) (lf 14161633475) (lf 14161633475)) (lf 15638241449) (lf 3350935)) (node (node (lf 127005338443943) (lf 1022439171270885398) (lf 127005338443943) (lf 127005338443943)) (lf 114912724082829) (lf 16040730801) (lf 3391869))) (node (node (node (lf 319495) (lf 10603642910) (lf 319495) (lf 319495)) (node (lf 11215841098488869093392) (lf 1044959921273897028) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 122609976533143) (lf 13872496543862660726840)) (node (node (lf 14027071633) (lf 126455917625396) (lf 14027071633) (lf 14027071633)) (node (lf 8389091373) (lf 8191075027137100775446) (lf 8389091373) (lf 8389091373)) (lf 140202699514015) (lf 3227913)) (node (node (lf 52231030431771) (lf 9372081016405773746266) (lf 52231030431771) (lf 52231030431771)) (node (lf 98531217785703672605851654) (lf 7969786164642314584102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958125) (lf 3408215)) (node (node (lf 7046832169) (lf 1022407286104293408) (lf 7046832169) (lf 7046832169)) (lf 12322848423588720623686) (lf 958563) (lf 810742499852582956))) (node (node (node (lf 1646745) (lf 837764092583657516) (lf 1646745) (lf 1646745)) (node (lf 1482805) (lf 1044959922616074328) (lf 1482805) (lf 1482805)) (lf 136903762043081) (lf 9445854497302812229816)) (node (node (lf 47832447049751) (lf 1035945568885194806) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576148511) (lf 1153030366324899862) (lf 34638576148511) (lf 34638576148511)) (lf 107598678076771388835266596) (lf 3293463)) (node (node (lf 10805829785) (lf 1022408384273760268) (lf 10805829785) (lf 10805829785)) (node (lf 5436416069) (lf 1153035865627951152) (lf 5436416069) (lf 5436416069)) (lf 8389501029) (lf 3539291)) (node (node (lf 11745468587) (lf 1022421580024102948) (lf 11745468587) (lf 11745468587)) (lf 1513254010252525584) (lf 2023635) (lf 98964972421172))) (node (node (node (lf 112711552835723) (lf 138550008840236) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855654) (lf 8191210129628363997196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1126020867820241098) (lf 9445872513900345131228)) (node (node (lf 2214797333) (lf 136351925076026) (lf 2214797333) (lf 2214797333)) (node (lf 516153) (lf 140752387293210) (lf 516153) (lf 516153)) (lf 9076843046387410583718) (lf 3457327)) (node (node (lf 99517413499043) (lf 124806918242324) (lf 99517413499043) (lf 99517413499043)) (lf 8560262142083443769540) (lf 7449927727) (lf 3285391)) (node (node (lf 95119232770189) (lf 1022435873809694758) (lf 95119232770189) (lf 95119232770189)) (lf 14698602707) (lf 16712114405) (lf 12482723845)))) (node (node (node (node (lf 1335443) (lf 16912449541) (lf 1335443) (lf 1335443)) (node (lf 12819243183) (lf 140752723574840) (lf 12819243183) (lf 12819243183)) (lf 103367511432038939215151174) (lf 17114800375)) (node (node (lf 5435957261) (lf 12080037940) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124557991190806554) (lf 140750239547412) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 69825364418639) (lf 17249067261)) (node (node (lf 14765260940) (lf 139651802185806) (lf 14765260940) (lf 14765260940)) (node (lf 11953940561512800755716) (lf 8191345248612301635616) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 9150634525732254580904) (lf 3162439)) (node (node (lf 126455112851618) (lf 124805307432986) (lf 126455112851618) (lf 126455112851618)) (lf 114912724033677) (lf 15906513073) (lf 3506557))) (node (node (node (lf 335889) (lf 117658348077086) (lf 335889) (lf 335889)) (node (lf 11879686313) (lf 1022435875957178438) (lf 11879686313) (lf 11879686313)) (lf 9076798002144061571222) (lf 136905775456473)) (node (node (lf 1812111379) (lf 9298185932829023305780) (lf 1812111379) (lf 1812111379)) (node (lf 8389042221) (lf 7010510428015306260502) (lf 8389042221) (lf 8389042221)) (lf 1144036915261587614) (lf 3244301)) (node (node (lf 122606352326807) (lf 138553901154406) (lf 122606352326807) (lf 122606352326807)) (node (lf 127007486173379) (lf 1153022670817132582) (lf 127007486173379) (lf 127007486173379)) (lf 1941675) (lf 3539287)) (node (node (lf 12416524455) (lf 1022421579755667488) (lf 12416524455) (lf 12416524455)) (lf 14027448523) (lf 974931) (lf 11543814188))) (node (node (node (lf 1812045835) (lf 8412553061706957799468) (lf 1812045835) (lf 1812045835)) (node (lf 3557072917) (lf 140754334498910) (lf 3557072917) (lf 3557072917)) (lf 1117012018962432152) (lf 2056315)) (node (node (lf 84023517546408279848181766) (lf 16912449590) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216705567) (lf 828750296124751898) (lf 69823216705567) (lf 69823216705567)) (lf 8707908163813707907236) (lf 3244321)) (node (node (lf 11208532131) (lf 1022425976460066828) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 8191210153817619808312) (lf 7047094345) (lf 7047094345)) (lf 1941733) (lf 3514795)) (node (node (lf 11745452195) (lf 1022435873675477028) (lf 11745452195) (lf 11745452195)) (lf 14027448521) (lf 2056371) (lf 1026919680013271092))) (node (node (node (lf 7527046280383705464964) (lf 9372080991117006307372) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515577) (lf 792716001010696212) (lf 1515577) (lf 1515577)) (lf 191321265094732) (lf 14093884496544902529118)) (node (node (lf 5972959257) (lf 9298185936127558189114) (lf 5972959257) (lf 5972959257)) (node (lf 4228325409) (lf 8191093047033168429088) (lf 4228325409) (lf 4228325409)) (lf 66527500755017) (lf 3408183)) (node (node (lf 125906229502117) (lf 124809065988116) (lf 125906229502117) (lf 125906229502117)) (lf 13893214411) (lf 1958119) (lf 3424627)) (node (node (lf 130303739076749) (lf 1022418282294476848) (lf 130303739076749) (lf 130303739076749)) (lf 14698569875) (lf 2072821) (lf 1035930177802911802))))) (node (node (node (node (node (lf 155655) (lf 1035940071326973957) (lf 155655) (lf 155655)) (node (lf 1062944631225090188) (lf 1044959919931719728) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1098999269854691524) (lf 2023543)) (node (node (lf 13892837515) (lf 102266258800686) (lf 13892837515) (lf 13892837515)) (node (lf 8120639541) (lf 972865486348091412) (lf 8120639541) (lf 8120639541)) (lf 16980353229) (lf 141304358953199)) (node (node (lf 14563942553) (lf 119860458373196) (lf 14563942553) (lf 14563942553)) (node (lf 3825606689) (lf 1153018272367902752) (lf 3825606689) (lf 3825606689)) (lf 15638257893) (lf 3277113)) (node (node (lf 8412526040113757855876) (lf 124804636295190) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14698537163) (lf 16040911055) (lf 3424633))) (node (node (node (lf 172037) (lf 1135033558861054054) (lf 172037) (lf 172037)) (node (lf 16040452263) (lf 1130525565012131902) (lf 16040452263) (lf 16040452263)) (lf 119311441748167) (lf 16577781975)) (node (node (lf 1319057) (lf 9297996781644673400884) (lf 1319057) (lf 1319057)) (node (lf 137451504287914) (lf 999881586956779542) (lf 137451504287914) (lf 137451504287914)) (lf 122610245099679) (lf 3416479)) (node (node (lf 34636831121435) (lf 138552827412566) (lf 34636831121435) (lf 34636831121435)) (node (lf 15369609413) (lf 8560036937906308562980) (lf 15369609413) (lf 15369609413)) (lf 909411) (lf 3408207)) (node (node (lf 3288670247) (lf 124807320944666) (lf 3288670247) (lf 3288670247)) (lf 130306960629901) (lf 1153052362330144976) (lf 3473791))) (node (node (node (lf 1253509) (lf 8486529181489698734110) (lf 1253509) (lf 1253509)) (node (lf 3959873587) (lf 1022435876628267088) (lf 3959873587) (lf 3959873587)) (lf 1549287205854838808) (lf 136905641238713)) (node (node (lf 10182836929063844724740) (lf 963872580610506806) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8523341883) (lf 8191183113528157863958) (lf 8523341883) (lf 8523341883)) (lf 1892579) (lf 3277077)) (node (node (lf 14966579351) (lf 9372081021903331885156) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575865450695) (lf 7305766433879904206896) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1859787) (lf 3293529)) (node (node (lf 12416589993) (lf 1130525562998865952) (lf 12416589993) (lf 12416589993)) (lf 14966972619) (lf 2023669) (lf 95666437537838))) (node (node (node (lf 1663115) (lf 117659287601196) (lf 1663115) (lf 1663115)) (node (lf 1098979476296319140) (lf 7010438364923710062604) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 104576584825607806998102042) (lf 2072827)) (node (node (lf 117658348617879) (lf 112162668904506) (lf 117658348617879) (lf 117658348617879)) (node (lf 140200551866543) (lf 140749299908634) (lf 140200551866543) (lf 140200551866543)) (lf 108203214782563847118798918) (lf 3309861)) (node (node (lf 1351717) (lf 140754333827084) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 1153042463234687032) (lf 15638012103) (lf 15638012103)) (lf 15906676941) (lf 3539303)) (node (node (lf 1417261) (lf 1022413883576811558) (lf 1417261) (lf 1417261)) (lf 1728595) (lf 2007157) (lf 102263507337270)))) (node (node (node (node (lf 1138821) (lf 1035945570965700694) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169894) (lf 1022424879901212728) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 134155184259268) (lf 8121147447)) (node (node (lf 113260302041226) (lf 9298086850338686091310) (lf 113260302041226) (lf 113260302041226)) (node (lf 101716906541208) (lf 855775192826560532) (lf 101716906541208) (lf 101716906541208)) (lf 1826911) (lf 140204310388927)) (node (node (lf 50031738707979) (lf 139651667968076) (lf 50031738707979) (lf 50031738707979)) (node (lf 13624713411) (lf 8191210140623480274976) (lf 13624713411) (lf 13624713411)) (lf 15638257833) (lf 3473723)) (node (node (lf 88859811084653856798556166) (lf 1022424877619511318) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8043708269824413548682) (lf 16040927441) (lf 3187075))) (node (node (node (lf 1351813) (lf 6862999530218191224862) (lf 1351813) (lf 1351813)) (node (lf 3288719405) (lf 1022431477776384068) (lf 3288719405) (lf 3288719405)) (lf 135804250415303) (lf 13872496543863466164312)) (node (node (lf 11879456909) (lf 117659824472116) (lf 11879456909) (lf 11879456909)) (node (lf 1024059) (lf 7305631311597431685142) (lf 1024059) (lf 1024059)) (lf 140202699579599) (lf 3383707)) (node (node (lf 52231030448159) (lf 138553095848026) (lf 52231030448159) (lf 52231030448159)) (node (lf 56630687899719) (lf 1153018272636338212) (lf 56630687899719) (lf 56630687899719)) (lf 811051) (lf 3293521)) (node (node (lf 3825541157) (lf 124809065988122) (lf 3825541157) (lf 3825541157)) (lf 8707854107422429315212) (lf 1153052362061512880) (lf 10604290078))) (node (node (node (lf 1384593) (lf 8412526040109193527340) (lf 1384593) (lf 1384593)) (node (lf 12550824099) (lf 1044959922079203408) (lf 12550824099) (lf 12550824099)) (lf 14564384969) (lf 136904835801273)) (node (node (lf 1243022086067363844) (lf 13690830902) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 4228243487) (lf 8560145016600784257046) (lf 4228243487) (lf 4228243487)) (lf 57731139018789) (lf 3211543)) (node (node (lf 1318945) (lf 1022399588180606988) (lf 1318945) (lf 1318945)) (node (lf 5436416071) (lf 1153029268558086192) (lf 5436416071) (lf 5436416071)) (lf 1663147) (lf 3440987)) (node (node (lf 3154485291) (lf 1022408385884373028) (lf 3154485291) (lf 3154485291)) (lf 44535523155985) (lf 2007219) (lf 11678031918))) (node (node (node (lf 9887797121270329483268) (lf 125355869110316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638441930775) (lf 1153018271025725452) (lf 34638441930775) (lf 34638441930775)) (lf 9224371956933029675210) (lf 2072701)) (node (node (lf 2214797335) (lf 119859250413626) (lf 2214797335) (lf 2214797335)) (node (lf 139650796044462) (lf 999903577189629978) (lf 139650796044462) (lf 139650796044462)) (lf 9076870068535266394310) (lf 3260711)) (node (node (lf 88255274414891845003001860) (lf 124805575901204) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564335817) (lf 1153043563148984382) (lf 14564335817) (lf 14564335817)) (lf 15906480301) (lf 3391851)) (node (node (lf 3020201997) (lf 1022424878693253158) (lf 3020201997) (lf 3020201997)) (lf 1794259) (lf 8389566565) (lf 139646903238710)))) (node (node (node (node (lf 1204363) (lf 15435874309) (lf 1204363) (lf 1204363)) (node (lf 11879702699) (lf 999900278990553144) (lf 11879702699) (lf 11879702699)) (lf 52232775720983) (lf 7986798679)) (node (node (lf 1187857) (lf 138550143057966) (lf 1187857) (lf 1187857)) (node (lf 1116994424494424216) (lf 140749836845076) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 69825364451407) (lf 9445881521099733975230)) (node (node (lf 1310860) (lf 119860592590926) (lf 1310860) (lf 1310860)) (node (lf 8338874188302428700867) (lf 8560181050895361425440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136904835899593) (lf 3547567)) (node (node (lf 127005338427555) (lf 1130525562327777302) (lf 127005338427555) (lf 127005338427555)) (lf 112713566560397) (lf 15906709713) (lf 3416479))) (node (node (node (lf 581639) (lf 102265185058846) (lf 581639) (lf 581639)) (node (lf 11879702701) (lf 140752723673156) (lf 11879702701) (lf 11879702701)) (lf 135804653068439) (lf 13872496542763149099064)) (node (node (lf 14027202705) (lf 136351522422836) (lf 14027202705) (lf 14027202705)) (node (lf 434221) (lf 1153009475603660822) (lf 434221) (lf 434221)) (lf 1144036915530088654) (lf 3260681)) (node (node (lf 52231030431767) (lf 126459138850916) (lf 52231030431767) (lf 52231030431767)) (node (lf 98531217821732469624815622) (lf 1153018272770555942) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941731) (lf 3424599)) (node (node (lf 7046897705) (lf 1022408385615937568) (lf 7046897705) (lf 7046897705)) (lf 12322920488879339946054) (lf 958547) (lf 94566925910060))) (node (node (node (lf 1646761) (lf 11543167020) (lf 1646761) (lf 1646761)) (node (lf 3825639461) (lf 140754334449752) (lf 3825639461) (lf 3825639461)) (lf 136903762043033) (lf 9187586568371679461560)) (node (node (lf 84022336846697872777953286) (lf 14630469686) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705591) (lf 8191345243114743496726) (lf 69823216705591) (lf 69823216705591)) (lf 128108474179749) (lf 3326231)) (node (node (lf 10805829777) (lf 1022413881831981068) (lf 10805829777) (lf 10805829777)) (node (lf 5973286981) (lf 1153040263674527792) (lf 5973286981) (lf 5973286981)) (lf 7315693645) (lf 3244381)) (node (node (lf 11611234467) (lf 1022424878559035428) (lf 11611234467) (lf 11611234467)) (lf 1513254010252492816) (lf 2023603) (lf 837768495663366196))) (node (node (node (lf 11611021453) (lf 139649520484396) (lf 11611021453) (lf 11611021453)) (node (lf 93696104730989123407855638) (lf 8560145011103226118156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1126021967331868874) (lf 1153060609606975724)) (node (node (lf 3825410069) (lf 138550948364346) (lf 3825410069) (lf 3825410069)) (node (lf 516145) (lf 6125057710773940551712) (lf 516145) (lf 516145)) (lf 9076870067985174806694) (lf 3211569)) (node (node (lf 125905692565667) (lf 124807723646996) (lf 125905692565667) (lf 125905692565667)) (lf 5302231115) (lf 8523735119) (lf 3482023)) (node (node (lf 97318390243469) (lf 1022439172344627238) (lf 97318390243469) (lf 97318390243469)) (lf 14430134467) (lf 2040053) (lf 12483338298)))) (node (node (node (node (lf 1597587) (lf 16912523388) (lf 1597587) (lf 1597587)) (node (lf 16040468655) (lf 140754334187576) (lf 16040468655) (lf 16040468655)) (lf 103367511432038939215151126) (lf 16712130791)) (node (node (lf 3288604689) (lf 1116991671687888948) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276715) (lf 720658405899059222) (lf 105015911276715) (lf 105015911276715)) (lf 52232641437727) (lf 17249067257)) (node (node (lf 1802380) (lf 9372081009808703979598) (lf 1802380) (lf 1802380)) (node (lf 13758931139) (lf 1153042461624074272) (lf 13758931139) (lf 13758931139)) (lf 909421) (lf 3211591)) (node (node (lf 126455515512999) (lf 124805575901210) (lf 126455515512999) (lf 126455515512999)) (lf 121510062301325) (lf 17248886993) (lf 3359103))) (node (node (node (lf 598033) (lf 119857371365406) (lf 598033) (lf 598033)) (node (lf 11879686289) (lf 1022439174492110918) (lf 11879686289) (lf 11879686289)) (lf 9076770979996205891734) (lf 136905775456441)) (node (node (lf 1812127763) (lf 9298194940028278063156) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 7305658333195195957270) (lf 1564735) (lf 1564735)) (lf 9371950412022486253726) (lf 3260685)) (node (node (lf 12819112095) (lf 139653412798566) (lf 12819112095) (lf 12819112095)) (node (lf 127008023109831) (lf 1153025969352065062) (lf 127008023109831) (lf 127008023109831)) (lf 1958115) (lf 3178841)) (node (node (lf 15637749927) (lf 1022424878290599968) (lf 15637749927) (lf 15637749927)) (lf 122609573945543) (lf 811091) (lf 1026915281966759980))) (node (node (node (lf 1155211) (lf 9297996777246626889772) (lf 1155211) (lf 1155211)) (node (lf 93091568007182266614972436) (lf 140753059471464) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1794139) (lf 1024123)) (node (node (lf 118208171532435) (lf 17046683702) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638307647519) (lf 855771894291628058) (lf 34638307647519) (lf 34638307647519)) (lf 9003056068993060733092) (lf 3277089)) (node (node (lf 11476967587) (lf 1022431474018287628) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 1153025970560024632) (lf 7047159881) (lf 7047159881)) (lf 2072813) (lf 3424613)) (node (node (lf 12550791339) (lf 1022439172210409508) (lf 12550791339) (lf 12550791339)) (lf 14027448465) (lf 1859795) (lf 1035926879268028468))) (node (node (node (lf 11745353873) (lf 98967723868206) (lf 11745353873) (lf 11745353873)) (node (lf 3825655861) (lf 972859988789870612) (lf 3825655861) (lf 3825655861)) (lf 191323345494106) (lf 14093884496544902529086)) (node (node (lf 10805780631) (lf 9371972912422530613306) (lf 10805780631) (lf 10805780631)) (node (lf 4228259873) (lf 6494001599448057430048) (lf 4228259873) (lf 4228259873)) (lf 66527500738633) (lf 3424567)) (node (node (lf 6641602578041397330052) (lf 124809468690452) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13758980291) (lf 2089199) (lf 3473779)) (node (node (lf 792728653582860428) (lf 1022424879364341808) (lf 792728653582860428) (lf 792728653582860428)) (lf 14564352197) (lf 16980549813) (lf 1135009369605242938))))))
set_option maxRecDepth 524288 in
private def p20300 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x217428d88790ba215042e4887d0b5a222432a889b125617442e486550cd619a41ef8c38913717442e4865511360f7c495c45b00b1226e2e885c90caa114444d49158206038235dcbc50d75222644486690cda240448188e58582239237fc7890dfd222642e864f10fa146c43c892b00b204044448915044a28aa495c54110fa248e05585ac8efb1e243be85c4923f1e043a149198f021b7248ac6690bb617442a685410cda08ac178814b011610f452e889b8cd619a444d8935123e1244495489b91362454491489b8926127448c48898cd219b44a4487d90ba142c28d88790cd219b443e8889009a240444d823712930bbc515489b8cda240444d824092030b1c16688cc9137087451548898a36222411d80589113146c285887d0cda226c4808889119a0b444f6489b8cd219b41778c2490fb21f4334866d1206226c161894913da239243ec6690cda240c11b82ad10f923f63c886ba914b041c61e485d900a21e42e885410b9216a42d38653187e071c05b8059005e00c453089e5099e28e2402c8790bb217442a085c9114a201428885a90b4e136432981c7016e30a2402c8790a82201442e81c70a3616a243cc5d10a82172428c85a706de194242ec8a50a9a1504336885d0b5a30b447e882300b202c41028878985b19b450582af060a1fec4e680b500b12176452866d18820aec157885d0ff630b2620c8a50cda23f44118059047e21e61568878900b22942e885c90ca6146c28c8a1f06060c044e68a0b0b46201245ec077040922962e8866d0b9230fc4528655143e041c18189cc914b144414688a511fa0aac45e48a5851a144415c82af114930fe2e885c90ca2042432948058a8216b44028c3d8166016261dc0a900b130e62288c37896e2972489c493092e244a4f6c18b0cd219b417789ec986b1b8c35949ed833e27b235bc6b701921dd43634bcb80862f2c3a24c338bb617242054c3186b603f422683d9185f1d0c3c0872c985b08fc02c4c2b80861adc3ba874508992016528854b006200b41d58a3912ce0e4c4024c2980620162412c82500b1309e0558058984b0b1c5154c238212016248ac497122910461fa83130681102620485cd08213046335847308e2150c6084c2186260c342034c1f84a2093c5f04b9d8cd216345ce4c1d8cca0b5c5f8427b8c3609ea5c4c6670bfa2e2260dc0b302b11cde3c48736983304240e380b700b11c4e38b8712982f1c0460ac7770ec90846117821098270cfc2774c118baa1a6a5ebc4c317ad303e30885710cf93036054808e9817151c2ef847484f7035413d4c09863e008a603c1c7052d2f961b6805896f70e041f7848108e92de63368b79054e2dec127825117c93016336848b0abe2df236cc78f0db1300e5e5804296f319b42a781e303ca2de2384c75b0e1130061f4841e8ee71dcc2994bff8afe1a4a5fec58304552fee312869297c7197c30986808f2b19b42f1824f04a22f8c23b46a78d4e1e525edc66306f215645ed4bf983be15425fbc5cf0bc6102a5fac56f00f60812341c6610d052fce33681e5054d2fc630a868097df0fc41f9802297db19b4174869a88830724120443b8882175421d4beb8b0215421c4c389070a008a5f4c6610ce62f3433fc6610c2215c433f44eb898613aa5f3c4c70b0e0cfc31384f697bb0df45ee4b9d85ce1a525cac1bf0372136a3b6c4c70996066a357c6af0eda14ca3a9c5631772080411b819a8d5b1ab43a9479f8ab211ec3a5c4970cc22e7433987930d5e1d2c3cf8b94973b125c1bd85770cc216cc2db867d173a118a3a6c7970e992f961c68be38716008a5f0c38306fe008a5cecb9d0e992f7e26484cb00452f762b78bb497b71e8c353874d0f3e1abc3c9847b0ce616dc2314bd98cc219fa5e8c66d05512f365e8879e8d57198435546a98cc21a143d286a90dfe074c1238bcd060209d2149c2930a652f5e19884ea8d57073c16886aa979b1a145e6820e8deb14cc3a887770ee51aae34287a70d561bd4117820e97ab01ec103467d8cc219f25e9c74b17a31e843c94bcf8eee1bd25e6c6f50eee1e9a5e5c7750d6d2f26186834284d700ac07c80ce84c309842e7826a978f1b0c5e2c7910db52f0e1fa847085430924150442b8bae178c21c4425884a10ac2f244ed898e13b42a84bc182ba06025dfc60504c92ef6188837d06812eee26284c906512ee60dd81b904012ede4e0834f13852ed633681d90aa12bde0d381ad15ed2ece01681fd074201f2000c00b000207a40b54bb1837a01625d7c2ed0b1a0bc25d6c4c70cd2188c2f24bab852a0a3c2fc82688dc71e443714ba783722e9a5d4c10502b12e9e0ae819c974b06ec0cf471d8f1e1c725d1c6670aca17ec33b4ba18cc218541718684973f1df43c4870c971719841238615053a2e2c33f4b9d8d4e1e8a5bbcb7708ed2e6e1248268970f199c5c34b99843a05325cbc4c509b12e56330857706f619f42de846297270dac3284b9182160a725c7c3210045128e33583f509460e1c2374b8d898a0c9c2704b8b8f461c2e3cb870a9713122c33a4b87891619e25c2c6610e961d3435786a70f261e8c339851f0cf92e0e0ec82a48edf19842bc81cf0cfe14cc3d182938f2e1dba148c29300a60a425c0c5ed050e18ca5bfc7a10f3d2df62fe867896f711d42f182a696f311d45bbc3fb07fa008a5bac3110691) (ReplayFast.packedGroup 6 0xcc488454d8cd215323b8c1c70f2d1dae080828e8ed315bc5ea47638cc22fc2000c1ad0001134626084d089cf130c273416d805205b20b7c02902dd05ae014816a863700ac18d406d804a01b2034c02500d101ae012806a80df009403740db8066036a06cc03301b1037601980dc81af00cc06b40cb804e032a0c7c035031d064601a8190831b00d40c640cf804e033a18ec02b063905c60148170832700d40c940cd804e0332064c02701910cd601b8334866f00dc19b4333806e0cca340c6610d011ace3d086b28ebb1e843b147338f421cca37dc7a10df51bbe3ba86ee8dcb1dd437246bf8eea1afa390c7750ed11b163c086c48e2f1e0439047038e2e1c0a39dc75d0e751d6e3bb87728eb31e243c346f98f121be238ac7150eb11c6e38a871a8e931c543b547318e2a1d22392c7150e611c6638a87248de31d6c37846e78eb61b9a006c79100191bae3c887188d731e3c37545c58efe1712359c7790b8914ce3b8853280871ae402146b18d66010a352c6b100850036352800c853b199414e46738cbe19ca342c6610d091196331846488cf198c23344638cc6118a269c4c109a5135626084d48ecb19a43b247438cd21d0a32ec4c70cb91f562b087d484d7199c1354b838cda2e0a5cfc66917fd2e563348bfa96fb199c5be4b93898a2e525bdc66b17850a8633682a0968306e45e04b3f81622eca34bc6690d2d1a5633486948d3319a434c46938cd21a4a34dc6690d350606017818088e719ac23944718cd611c223bc66b08ed11be335846e88eb19ac23a41658996059218bc4c9062d13de26384f680fb00b403e44db898a136a26fc4c509bd13d626384f489e7131c27944f1898e13c2277c4c709dd05fe017817e830f00bc0c34183805e060a0c2c02f03090ca60188328854719b415142a58cda0a92153c66d054d137626284dc89c3131427046798cce19e233bc6670ced19d63338674967719ac5bd43938aba0e4a48ec56312392ce63358c0a965300c45dd4b25811a0194530c0670aa1031e02180c7126a1aca52ec34509920c4c2f243f98a9207940f185e507ef0fdc1fc802289d315c42744a5781560ef452243b987720c441a14a518b96174c3284a4580ce023a51cc5f5098a136c32981c30ff928ae2fa85110ca1289e497849b1085287e3108581098e142c60949ed9236127449344d98bea2e4c26c49cd8c4217dc228865490530fb4206465b9236125c49746598cb2171c32d48018206040432a47fd8ca2194c084828e8fbf17dc1f785e48fbb2bf4544825b16151f562c083db0b591f2626185750c32062c27447c7898e27b23b2c61d0e85152e2a5891d103e1d9415d8767855e1ee23b2c81f0a96287c0ef87648a97152c024876d098e27ec3e787e9031620623b2c02d005e0aec2fc82070f69152e40f826b143e1d9c2a5867b002601244e6819905de27b459f87650f8b0abc3e44765855e1ff40c587e68a971d9c0188393002601240cc89ed0a960b3416887c68a97012400981990a9617e43e2454b8a9617e43ef454b8af2184433f87a70eee1d942fc87dd0faa062c2a545f9805e17e23b3c767100218745ff874305da050c4c24801855e20023b3c02f0fb617e62fc8b9a8d6b20a4164824504fe13042ba861903161ad413a84f90e0613a438b8766943f0ae440f49ed8a16187c32e49e58a1615f42d4472b8eee1caa4e6c2d1058e1f224cdc4930cf926160168116884f109c2f24919982e24623b0c02d005e1d824b3c02f17352476016802f046e07541014919848a09fc13a49178a8a16b2452cb9f0b8921e60d289f88553085c10e82a890bb010c48e806e8ec30764103475f808a012412047438afe1a5235ac02f00622c9459d84cf167119762be84f08a9b12cc5ff454b898200bc0188b2909d2133c5a0454187de12142074393898a17d428884d884d709ac01680310a9615041d5802d00620e4c401454184d600b4017885d0a9a168c10185a30a81174622884388a831ef4016802f0a8117263bb87608a83282c4f281eb12cd0e4e5288a390726259a1ebc7810d6a010a135c26b0b92174443c885d0a36150432e85ad114a27341eb864f0606287a361c043186a05aa25fc75f0f121e621ebca510b92174445289cd014218a452b835b01fa0f5c39687810e861132135c5c90ba221e442e851b0a8219742d688a50a1618a41d88a51139a028448c865514ae0d6c07e826b068e29140548037076601640808985133612fc48b426b94a2295c1ad83b10bb61744209844b0e861d043c087910e5a1b0c1ec826b087e02a44cbc10100b109ae1c883431792006c51c839312ce02bc03e81f713ca261412e826a9233246422b8c3a923329441d8866b0cd20d1c52283b3186d086610c819a914b22943cb8654922f02ec20c844b01b221f639f86cd8f1e1b3225fc66b0cd219b409184bf05e2265c0958a26900b30543a84797820a30f23bdc7970ef6171232ec80510fa217427c8879122e17242f78555098219742ed840d08160c6423c84d10ebe1e243cc86728d6f1adc02146d182a6246436849498e8224d63c886c2921f11ec487492b808601a448ec8fd0d65245e2d1864f123a02d450f89171415247632785a30a36287c5058059020e245e18389cc922302ec06c489b9136247424889289137124c24b89109113245c24e892090fb)) (q (ReplayFast.packedGroup 6 0x339649a8ce49adb24d40674d6b804e00ac4bb4d6980be02424f3c9e7140e069c4fc49e7836a06ac4f3496992f210644b44d67879e2f2a43ec0d910fa111a35dc09900ba049403486bb02a535961a786b09ac70a0c44e4d61898a131c0e5851d00aa0a5a44dc4c50996226a6afc037006626426aec5d30bbe131c264843f087a0efc1a14183898a132c0e281829ab70f0c66a4b2997222ca248cc61905921f240c589189ab30e6c6abc3690651355611e81cb0b51354e4f0898104b628626a8ca19060e281a6a7c18b13d5353605883e49137070c0c148898cf6226c4444d4b937626d412d896c943b272c50e83071411352651f8a53083226526a3c69d173d17ee2fd867898f3180c63c4d45892623aa5e5cbcb088d338e0818ce29a871b6c49a80ca9a8306f40ce4c3982ba05fa27bc4f7187213ba190c5670642138269fc56f040d34f631d86450bc934ee2ce85950aa134e63ca8d3717a11e562f187949a6f153c0f181e50f01061e0e181869a4b1f1c4f28d350376349269ac57d0a16169a64cc40d0746102a2d8c3ed193116be2d885350b5d2f4e3398bd3122134ce2c584b517d934c619f8c971a56110c27b8915037e00740cc4d2f894a1a6a696c10101cd1d763ae87928f2b11dc1c687949a570cfc31384389337184c4cd4cd783ae076c66b4b8d8c022e32694c2cd17b1145e0e0824089cf18bc28b84e69a4f09341344d25816e090265bccb717b1348e0e281869a4309143594d1f8baa0fc43288d1d86da0ca268dc15d0331311e2f18d05188e0a9a68cc38107160ca268bc31f062d34561f6845c9a272dfc5ec4d11849a0992687c209040a05d40ed80229a1b0fbc2428c649a17175432b4c798ad231e2684c51b0a960162683c25b02d5030e06180c10bc90e9e05d80ca87330e9c1cc85509a0b093c0f182a69a0713940c74d0181421b74396815307a6048c1d88cd48b1f165c2c7855099ff1c6436b4ce999d21b8267ec05308b933ee026845c8e371c6c0644cf987de12142384cf786ce0d1a67ac5c70baa102a679c58d05d61a6238dc71b0d9533c6083845c99df03e467045ff86a60f5a1d0c5ff0cf10e561ca83a10aa133b60d78029006603c4601470982b600ec01e86f10e121b9c0c8828909f605ba675c3c1012133a635c818e999702946654ce781760322672c0cb001201a2671c43101c9338605e80c899bf1dcc3678935019133760c88cdb8d721b8266cc6e70d91335e126802299ab017c052808e99a70e1c255847699a307646168249049e08141038ccf8382060a666c60504ca09a40e1818097cb00c45f248a7914e0ab4428485f856e0aac42f4ccb80be01f23c6c2ef01160bc239dc73b0f1933262498c50998f18145f7840c998b124c496451f8a3e2f62661c0bf01ad0f560d3819287a30f4401f83d499830d6c5274943947a27d42728a549277250c27d893a997f040414a4cbd87ee10f265dc0c5004532e602a82948f1f0d843c74cb78eb21e9265ac15b02d532ce0fb818099630874054824090970aec15782b9109532be244840a995b03fc0734cab819632a649a86ce8e8b0b2c3a24ca797a209440744ca583be0a82651c1b11805328615182a50bae151434a4c9f8d7e1b1a224cc0308911d1606a861b193911263a28448993b09fc122827699371ea43ce86830d02147c2d98672993318142f24c978b0e189c19f84ee85c70b8c3b14c95848a1df2649c5310539324616c81d30ef1323e0ea8204991b02640374c8b8b1a0b9c34d4c8982fa09a2629c24918a631d2643c5e1054d32162c284f699070a0c3194ba1848e0b545d04c81871215425e6c673179a1a0263fc3f9054d31f63018b9689eb17d427a4c7b86560eda5d0c7550d5a1c4c3d487790a562e8263cc17d09b531de31384f0982f305c13a4c7584920a8a639c605081931c6290867298df1acc3c94c0181aa186c6004c6d8206039a635c37d097131a60de819e98cf01440ac4c658c0a102a631c601065131861f6840a98bf041414a412180f6048262ec24904c9316e0be856909c13166207810706d6117262bc1d917a1315612485e498a70a9c0ef82f298a318242f48522989f15542f78672989b019404a4c4b83b20a82624c1e3188f07945f74c4182ea080227ac61f09e92f561c08bd4970b15bc03d83ac8a472e1423185230a5219cc5e6867c97270b4c34044f58a1213d22c4cb6308322b2227ac4ef09ea14d42c48b9318820662622c3ef080d310e2c484ee9883057426d4c3f861a0d0261ec48107de0c9c2074c09849630242074c3b81c210fa61cc1bf033130de3a684628a2f1d743c144d98a2e136261ac10101c130c62f584fb0c6130b60ec82a69853071c1474c2588f2118a39bc41d0e6e1d3a609c1df17a1302e1c383ef08ed2ffe00d808c97f702ec06d86cd0d492fc630e869297ab12042394bc58b1a2e525e1c5590ce51f7e2b387de972315ac2fe8b90978317a45c5c55908f62e2c5e98672977702ac0494bb38b162e525c8c48d0ce92e2e1f4847b16ef0de4231491186f6118a42ec37908c91f7e3008327172d1e8630e87978b161a4a3c8c0a901251e3e18683448f1313ec3174787804a2172354c2db0d511e063358b7689b3131426c477f814230c2355c5790d551de63328b908eef0b5c5c544e9898613a23bac66b0fbd0aa633682a88ee7) (q (ReplayFast.packedGroup 6 0x22e274dce9b11720adc43a4e9b85720aec4264e998b062fe269fc5831a7d0b0e16382c311313a5e0dd82409d2b0ab443a46978c4a129434b4e93894a2e52748c2bb10b50e9625682e907493a3e44a8e8d8492395a1d5c3db06fa0eaa745c5a507552fd611b81d517e93a261ed837d170932ae05d80ed19553a1e1758dad896a36b2690cc830f06183c6904e798c4a163473c4e8589661a6a73cc4b31cf13a0e1748c749d03053c08b4e7f8c4a10e273ec2e91705358e1438d629cf7163473cc2eb0d35320e3078c829cef130c2b9837b0eb539d666581169ce7151c2f24e719c3e1792685c5cd1a1539be12482a69cdb0b941524e6b8c3e13ba734c5cf0bae195a377c57b0eb51b4e37786d29ccf015c0cd4e3f8f1e0f326a1c4450c6532ae65580d6978f02f40654755817a03d46a1456b978e054a1d0c56b074116161258e3e89e3161431184f08a5f19943a787550efa1c4c297829c9a030f5c680411d80e2047271fc1d71c7d399629d854f040d3226017802d03fd180e3018c889cc714ec2d54c958c1e3252730c053009a090272fc0af00f939760e38240861f0c3c1c74e5b824a2b1272cc04f009a0a5269bcd370f2a0a9a26dc60309b50e965e885450a9e1a6c2ea8476872f0e5c1d285509caf0b9c6094e55898618640c58e309ca71bec3c14b8f838e0a522b3c61f09e1136e2b38b97171e136a728c2e51949393e2a184769c9b006c0474b8f82f22e3a275cc1509d52f8e16984a117c5392e0ef82e517a13926169849b0d01391e4cd83e9092630de61b87a29c8b158c2d64e4383a6091c720c18b04ea083c620cbcf0e0111be0eb8c4087fb0fec238847307fa0e3401143fb87f60e2c2374e158c1e38526b9cd7304c538fe0ba81649c7b0bbc71dc249185938e60c58c170f9313ec3e44d3f83aa158c2a84ccf8ade34fc66782049b4b0a0430786309a1314646844c7f8cda31fa6c9c1af1b49347e07a8d9287ff0ffc68f43f98cda0fe2354c5790d511b4605f86d09a8b35144774e2f88d22de261ec6011879389e0798e2e9c4303dc7134de986d238826d3c0f71b4d36d61ac8db49b5303cc6d44d85834a361235dc0ef0d7535562b18d549b9703d40644d038356340a683c1af1a0d2e8624d8ba09863182c6184dc7838a37a26dcc1071b8d36360528dca9ad30db46dc4cb5834a32d268dc5371b1932ce0e08cb289d31844274477381da1dca2a6c6250a9908660dd8218837306e468d4c5b814a35a261fc60318b514e61b08c3e87730d8c1dc426b8a7209aa5e4c36117912d060178b409c3f093470f4e37983e0a9a70ac2830c61323e11b8c8e9a4f187470a476982ae055402c43218c0605f43b4832103b6075c69380229847071c6114e358652006c03e4e33838205fa718c77b0dfa09d26f4c36d1bd138be20c80bf01b531f60bf8c7d030138b60d584cf1c57056c0b64e298bea136a6cac0a9012236545304e2784b6033a712c2230aa1388e29a85450401388601880b100b1381e0588e069c3f092c0114e1d8042060270dc3c31c3302ac1f24e178b020df42b085509c2b1a7c5cf4c558cda3152709c58d05d61a52246c24b049a0e221d0c48d074138462b0837d1c1f36ac0548b249c1b17342ea865499f70d8c1a145fb80a233ea2b2c5650bf5382e3cd85c909a91dde0e987769c1315f4277433386aa0c2c1d9833299cf03b46734e07873a01f2702c1e70309380e05c80c89c03014c0278158971b159c5c64dff827e2ea26fec1f50aa137ee0ad818c9bf30d9402c4d5b828e356a6fbc36307820d026fac3c9028233526f9cc030dbe054a6d7ccd514ae36ba6f8c3c30156023a6f7c6430c72030a104c0a500b107fe0ff853d041137b601b86b6998f005c008801d198d37ae1268bbe9bd3135c28e4d439a86054a6f3c109052937960a081589bc70e741f24de180ba01aa6efc625095e36b2368c0ef024a1b4406c4ddd839601626edc4851bb30fbc23a4dd7820e029c0ac4dd5827205626e9c5111ba315742d44dcf80ae0a526e6c10917611d9634f87648667106c1994dcb99aa0b946b44dc987de11c26e3c36f08b917fe01b85fe9b8b004402c4dc3801e0162672c8fd19c9370602680511a2936fe1b780b507c936f618783289b77072c28e406381ea3382030c06100c615426dcc4d7065130e60dc8c388d6f009c35b4db7804e03e41ad86b69b6b0c2c27283349b670fb42214db1877a36be1e285509b5b162c34d4bb3895e2eca6d5c217043e15426d4c41901b1369e05e825b019536960ad86f10dce05ac117818c994700a4079803306be328a6d1c0bd129303e40648949088d36861e38a449b3f006c0484d9d87920d02633c10718ce33c26cdc1a502b605ba6ccc3ed08a2365e2fb840c9b2b019410b80909b27054c5e380c89b230d841e48c3e9b1f25c4272897893fb0c0c18289fc9b1b15246c64d759aea274c12e89749b1b081c6bc8204970f15b42e58b869b1704544ce4d8984b203dc0654d8781da02ec06b4d71860625d26b7c0c517bd27866b78a3506aa293a43ccd7110f227826c2c25d1969360e07e80f512f936065dc819c9aff02946bec05f011935ee017802d040d35e626284cb199d35de24383289aeb096412b896e9ae709a41484d71836206ac4e74d6f86ba0d6451746c382b61b0a6b6cd6d0d61257e04c80a112bd) (ReplayFast.packedGroup 6 0x131c264843106893bbe0598ee89ddb273c26789ee91ff13142f082af185a23fa487c54b0c9a1032268c90f1261097e12f84d0875304541d44eeb93c628240f589649dd304ec0ac4ee7837e1db2772c9fd13760c044dc4ee383820602770c36b081539ce0048dca9ce30dc447a4e6b8a7a15142d44e4f81663972613c36f184d332622886508f130fa4664451b8a32146c02c460b8c161e22711c5771c4534be19888f298832c842728b148527142c73542118ab60a4a0e7c1cf0421147e122851e874b0e942eb85e31c9d20166d58b24842709ec62082128e27201423b45238926148a342c29116bd14ae23d8bc2870f0fbc1c3429d89260fa4389816d053a1e8c295868497af0d8c1a244778c2e2f5a1c3c387095211da1c6c6050cd6151c1c68e70928319ac739847686430c8423f894088cb126423246758bfa19d247ac4c7098a1472190c321055e23d2131c605037206640de826290e707140c043219a5e21cc15b82bb116e25043028320957307ac55c4edf8c0a09a413281c318bd2f5e2b98bd69db7124c30985229a5f38ec45b856d0572250237cc37d0df133762bf82ed1a5d1d460ad8cdd1969199633287509c9f393c34d4c9187d2042c23347518932042c1bd8ebb0e1e1d4464885c308cd139e30683310ae6139a647c57d09ed30562b18c8e89d31e6c3cc8c150eb213a41368c3089cf13ec2734ed78b020f32765c2cd0d013ade75b8e6e972718245c94ec7859a1d8a341c57905a21a0a149c1cf05253aee0e986ee8a5f14bc23344eb8dca1c1a211c4eb08453a762aa8bd28f2f12d43cb433d867a13da698c5871a613a662b087569ba7398460d44d98bea15fc30e84d898330d941a24a2b8d42369226cc55d0a22374c51584d90b4e306432948bd8ac622f26eec3711bb92e262af869d17111e8625a87a09cdb12445c54e3789262e2a711c6090cf936962af8b8899af0fb4228843c918b335c46242158376058410a819899af325c4634c938e560eda361c1a50d8531e601a8c0298bb0dac01880a9184530fe17f8b5e818f03e405e80c68f9315843e44c2583be39b22b7c56f03b201ec1938e37075d30763028268981312545c54b7d8c0a31725b6c3e9092224420becc3f02fa180c1918cd6953b02ec35b47c98d4616a239fc2af0e7d1dde23f89448ebb08f471147578cda3a621d5c56107551d1e2e78c088e7f1cfc3a3417d8ad230fc0be82070c060c8c0388e1e8e8f04344a2473f855a04342b688768e1715842d4456d891615b45be43e586de0f9237cc3db079919e6024802f008e0a5413044d5989e1d743e4442b8cd218942f284430856040c06180e0897f189c76544a786be21f2086c10d08ff17f4190410d855e0b5c307810d17b215dc7638c1d08fe289c32d808b112d11fe76d891a84bf12fc339410d821a097c190c48b0cf1097e2fe810d855e11fc3d2810d1d3a1e8c156892709260fa43a68759103e21d412f8445094e17ac49c83210c0624342f18379184a3192253c7590c1e091c33282991c2a1df427c84c118f23aea140c30d065105b6385874d19250436209847f0f461d343d287590dfe1e9c2e482d70c1e091c1f6810d05060ab413b827501a222e4302887504be11140798c6518e632bc23c8319121a0de41408e1509f20d7c0d58c79088e24e43a38ed70aae05b426a42818b6e17ac2318939091e180c2eb843c84bf0a0c3078c830c6a17ac27c8c79127104363d1870b0f4a1d6437f86f905ae183c12382810bda0ac46d2827704ea18cc1af81ab01e6111c3a3873f0e821b3449a8ce704be05b43bb8c91021a036223fc92f08fe1e9437f82d70c1e091c1418277090a249c06a88431b92050408d447f925e1e9437f82d70cf618a41238299094e121417886a30c1e2db423f8757153a1b141418ce704ed3b7672c8ba89db712147664c818b02320243ec0f310f9324e64984669daf13042ab8ed69db30ca42074ed78cca15e40e9875a9dab12c4695476f86f21dba769c36b081d05b60ad816c9da32f2421f44a7890a129a767c28304ed1eae0ea8583046e08aa389c7130f561c4435683e909261a1429484669d9b0fbc1c384748dcf20c443f808b115905b637886e7031e30c40b64ecb867e110a277c57909dd223e29d85430b5107e60f881f90aa113be2bb888e86731434313857d067213ba3bbc5790eed0e0e03983830759344e0ec82408e071c0c13b48a5848a22c2293c5630b5114862be88a48a3f147c29085271a2619ca764c5611d9131be2608c6f189d3b26018802d075d3b1e1708ea69c47070c7118d549d87030c07444eb89d61ce2452c55d1d85067e0df819e8a5b14c429688a50ef1147e32f877b0efa1e8c3cc851e9d8b0b54123810b0a5d3b0e28385a88d5f15ec1bb86ae8ddf0dec3774b978aba2e5a28fc51f0ce513a627d84e89d83158c1024ebf892620f275ec0a7011d1a5e3128e130d2d3aee47882af12712dee31285e48d2f1a5c5d78e928ceb157c34e8674894f129c5bd4eb98afe1a6a75bc54f08e93ad601782689d671634697c6251a5d3ac616682d111053abe1688ea68cf3157c33c4ead89422482755ce9d11460ae447b4ea98b020f6c2d54ea78af22f6249dc93b127d3a96250883e9d3f15e474f4d139a261e4a751c2d3106d0b0e16188f91d430b444434e9f8aee223274ec2af0556)))) (q (q (ReplayFast.packedGroup 6 0x63609e8a21020227bc01a8027098a131c105818d13fe069c0a280e1002e02340288097014e02ac4df8a2f01ea1ac4119c35b13c228c43278dba831b04f451081c70ed609540c682330d1a28da119c1c71a4e32fa0c6c20b05e6048c09c89bf135206343aa413d857e14fc29b823313fe1c1409e83b30b5504f617f89bf0202177c2e5813d01ce10b42064705946e27bc11989ff034e040401a80270b3e28d466087050d62025c04f8dd5137d1c1607c8923146108ce51b81c7020227bc01a80270b42333451a828f1a9e06ac51880f90d6208cc2f084c50996172c04e895b196609a221cc0a102a50ece5198a210ba614fc51b89ef0a8e177c2a484c5098e192c2cf8dbb0b4228bc1b3837313fe08ac51683cd087228c410684150766222a352c1a7035627fc5288a3489d7048c0ac89bf024a26a2224c413098e132420b841b146230645164289824602a44d48125175226fa0c8c03503561ac206ec0b301ba09c4136898f190e288206ec0dd14a228d43168a31020e2eac60d81230272263c655897682a3212c45040dd889229443528a3513ae056c0d4827d0ba6131c26485cb02a2015c27586571756306c14481230e0a1b3435c819109ca28b41a28ef1082603744c744eb898a131c47188a911c1054622489d702b602cc0a8820b035209040f38bab051213ac0b546a593ae09f42e985e10b96041c32b897704ce096c44f4449835200d426284cb196635e44ad825505121c1c51b80250b42169451789e1013a300a0c6c09912b6051410e805f012e02320a8c27d0daa0634138898f12ee275c0ad80f71ad606a401a8151050628dc66686a500861ae4398818f0b4228d42728a2d08920d942268a308893131c26483451de2104c2248a30999b33042d08a3499830d2c780835319733bc45164c8781fe3ba20c6c97701ee35ac0d48189006a275c0ad825b031a1bb435c86e30e0a3714144815114a21a9427f8a34975709546bc8cc113ad29462d08a3682a306a464389d702b60c044ff8bab02a226fc35c8a51031a263c13680ff1dde28820a8c6e1190e275c0ad815103ce341c4bb4151975626fc37081510e0a321c4eb803b035232e4510826d0512330612d8976997304fc10e8dd2975702845d542338b4a28ba0a8cc8713ae025c1438151196a263c11989ff197226fc17e80991442256c0a2821d1af92eae5d58a2e997303fc09c8c1a990f321c18089fe990f09f436ac5e10b9609946bc415185060a1c0d489d702b632d40c681e704661bc44ff86d502a226fc5d58a2f013a256c1d4c5470a6e0ea46654bab8b4a28da0a8c1511b0e25da5c3ca5d145929460d482710319240e2a485371ded22a627d832090c3131c26581bb0339214e26384cb037e06721cdc39b12062e1c4308853055a22644544861856e0aac44c88609207294446082ab1132240a528c2b919710e6e1cd85e10b9609924f9c0551b9d250e02a8057051d24ee2f78e6c9003250c2268741126a032c6c7898087370e6c400805500ae333414748018736321c2ef84c50992172c5948d7710020a44326840a9003321c1cd84c509920e8419447c993e628ea1cdc8010a7e14dc1cd87c90b4e193435147c9898a1324643839b06d60ca401888010a7e14dc1f18c230b5219343e4439b90020e6c52f8a5112750e6e64384c509920e6c1b08329091224fe2ef88ff8b96102a3bfc77f06be0d74523477f998229521cdc39b098e24fa1cdcd411002177c2e589430736102c35186291a82200447f8c870a7e178429b8d590b5627cc0e38bab0062131426483290ee20e443bf8e0a9ab313142648d5893e7293c27289f29c1726dc27289c88737321c400853f0bbe131429b84c90b96382c02b81c706520e6c2d54e0b90021a8c3148c870062177c26284c90b96382c19483911e120e6e1cd840a9e1314fc29b85ab14761dc43bf89c09c1723fc2f08bab80aa2eaa47fc5d30bc2172c6438e0b06d6176426381c302120a542288a5d11fe35044008a5f13f6290c272893e9c1723fc26281c3190e20042e985df0992172c328829500aa251e657832891ff070c6a784cb098a06045c38167190e0c6447f8947128a15542f78e0b189d251e2ef85cb08f2102a47fc4cb098a070c0c08b8711fe251a780c35906be28c26e2c9d71b3627ba6a7c1090c9a0a526a0c4c70996350265dca2d099e2762643cc871dfd32e615d82af1e01321e400853f0a6e248c643836f0b4d321e08488010a7e14dc26584c90b96248c2d385a90cee071c05b8b8f1b8a370c2a58022924704242f085cb0c9a0a4414a81c304d122662a48c86900332e432585d30b96226441089230a360a34400818311760adc43b82371975248e29f85370476248a44ccd4f098e132c0e5819d1131353e27c82ef0a92131c7378f08913324fc44c88df0592353a784c8bb127e226448c88de9973131c0e584c519721472783c3730393072447a493b898a131c49d4f05898a132c7714ccd970e178426284cb1999266626284c703962662781cc9906513c062f088a9185a214a77fc5df0b9610324ccc36d0a39134626889448d77258c4cc86bb13653bf605a85ac9df725444dc81eb1369268e4d189a5060e267277cc1bf033532ee2ef85490bc214dc26584c9040601c465d4ef780e2081a232c37b08c93bd61ce83289de7177c2e5840e9de3) (ReplayFast.packedGroup 6 0x27435280c701ee03e44dd8c5d1389031e06389b510c226dc01a89c9036200a4358893519c22672052c96d0a7e14dc05280f701f226ec4e28c5d0b55029626484cb0062017c01180b912da270c4e480c7136a06c42ef85cb0412028c4dc8861136e056c052820b046a1dac06586c10d8e1ae43728d0302d627040f383611de23264665476b92da09744da42358bbe178406240a58992132c018805f004602942ef85e118b60234062853f0a8e131c0a380df1c7d08264e480c7136a06c44e1835d04121324265803100be008c05c86b712d908262ef84c50992172c01b8033138226241b08ef11e05031e4e4853f0a6e1dac06386d50b55031e4e4876b13860d7426284cb0992070c44d818104aa25b40138209138a03e43c38235074632cc19489b906c2362c05181b5138200dc0634235804e079c1ae85490a6e2544102809d19ca064411a89b68f0f151c5c283a8841300c42a384c50a6e13241b5840302120ca410483ac8ed700c42ef83691ab202ac3b581c3113601640848c648ed7131c44589c106a60d2c4a88025098a132c4dd876b03ce3c140c28b41137209544db809b12da03dc067893503211dae4dd81b7098e222c4e08353006e1314264836906520e441a5895112da1b5407b89b901361e1a0e4c1c9139501be1a583690b461c1c4a889b9013613142648329072206344b689bb01ee01bc35e86c5019e09540c18d4a8e0f131426581e710e63bea221c4cb0992017c44f41c9800e00c4263883b06d60724383844308a21e3c3b544438e0e02d40838db902b2174c2ef84c7028204e4221888b87822f22383c1c906d6100c1d480310a8e14dc1d687071115227e3aa8022911702b429f85470bbe178426584c919e2017c0118755011e0314778842d07991d562ef85e10ea922262ef85e102b21d5609c80c48e0f14dc20183a90a8e0eb405681070a7e131c22888890e0d07263aa81c891131e3c6f283cc8eab100c1d480b5020e174c2ef84c7111236e41ed8bc90ea922261b580b51652041c29b8d089077001c41d885386da21f241dc83b10a521f62ef84c50992172c4a348538a6e14fc2d3483b800e177c6ac88fe8ed7041c05a85d30a7e14dc2e585a91846194c6dc85d30bbe1d560ac81410272110a383c53708060ea42a383ad0ba6172c3298107015a0dac0188bb10a7e152462e8cd518b604fc11541c986d6072429b84030752151c1d680ad020e00c428d41c98a7e14dc0e485ac8e0b121459c46f7817e21f2368c34b1ab20462352c53f0a6e16aa2ecc0ed153913ae05a8ba888931314264836d0767122419443a98bbe131426485cb1dc20ca21b3c88912c10d2e26284c906d23bd2144c39b0ba6177c2638bc90886222212fc5ef0aaa097a12ccd4904b2105420b899084b328f420d8992835f177c26284c90b960db4781413d86ca3bc2003c00712ed037604c86d0819b131c2648bd6800f001c0668a0f036606bc4ff86d513ad001e06e8a2f019a283c07b8007131e02ec14480cb0d8e0964372813c84b302ec0198a2f019a283c07b8027098e132436086c70d9a300c1a589e1069e28b41a2841301b609c442989ee800f001c36380cd141e03dc4d480bd04b2032a003c0dd145e1b94003813d814604f41d489fe846b086c3b6400781ba28bc11a80cd141e03dc01385d30b96300c01b8a2d000e0d941b38a31146a195c197c62d0641001e01380dd145e08d40668a0f01ee300c01b8a2d000e131c26483451de2104c4a48a30846b0d2c1ad834f197228c206ec0cd141e037411a89be81bb033450780f7065e03741d4c86113dd0cb60f5832c865f27fc0668301141d0cb602e809b00d10a260668259141d08d61838a370b4a27fa09dc1b50bfd033611a813b135202f449a80cc846b095412e889b13ad04f651784c50996028c04e80a113fe256c4df8cb30752275c0f38d848277350409e895b005a04ec119c5df0bc2017c6b7418d8396193c738413d93de04ec4c780ed0d4a00d401385d30bc2176426385cb046604f402a8109020a28c44df80990d6206341a88d5d170d08ce02880970d6202ac0c6c4c5098e08cc517413d93de04ec4c780ed0d4a02ec01a86cf004e04f44ff8235031a288211ac09b0d620d2c36785d30bc2176426385cb09d60364209844914ba28cc516814b069e0cbc1968a2f078620ea09ec13b131e02ec07686cf046a2884144813d01b2052c2248a32846b27bc09d898f0d9e06361398d87026226a209ec1c7043a0a3c6588e3b05d904ee080813d144204ec4ff80a9028a0874046801701c104ee09e8a21020227bc01a8027098e13240d3813b028a0ecc0c680510106029c0558343137e28bc51680f51ac90636080813d144205141d989ef034e063401a86f7004e13142638705137e03d4358834b198208d43834705820204f47748a208767025c04f8159137d04ee09e8a210766025c04d809f12b626fc02f813b01190ece4f781a7031a04f45108101006a1bdc01383b30e0a08d435880f51dd226fa11ac22d02020d2c6608a350396192c02c802f005a3bac11a4705827a28844f78035004e131426387050d620d2c66087079b7628d2382c54901ea26fc09d82ed1cde0a421d9c101009e0a544f7813d14420404013853f076628d4660819101ea03e44df8a310276193407382f3085a2e521d9c64b146d)) (q (ReplayFast.packedGroup 6 0x1a64b180431365002601b806d01ea009c29b80070006100c1d4854700820eb405b839106d600c41a980690d621adc49a8009019e01ac12a8d7912a6308c710895880d314dc003800308060ea42a38041075a02dc1b58031036e06ac03489591b9a2552034c007000614dc20183a90a8e01041d685a3072201b464681e71e0a218443c40438132018c64f8de08083001c1a5800308060ea41c8806d0062177c2f08041014229244bd89ad00be018c5ef86cb018a1c54081847d08c2292c216814701cd010626584c51966001c001804112de0d2c4bd808508060ea41c8836b00da00c42ef85e100be218462e8bdf12e225d40628035034a03ec7788979069e3402020c0af000e0d2c001836b00da00c429f85470bbe178402f8bdf0172031468f81031de2048c04783cd085a039a002c3531805000e49f8007089201a4001800514aa06ac6a089f4800b000c03480051a82131426589e7196621e2002c003000a06ac034806d008200f40d184c5099635044b8895510f2226c0c0825503ce279c67286db02a6350417c89eb024615242f082a7043a0bb2002c003008200f40d18069000e24fc6ac877f00da131426589810392226c0c0825503ce00144b18ce50db61d040a981230d7634b465f84130c52112a002c06d00d2000c0e484c5099632cc1828a068007000c4be806d1b0601a40c18259000e24fc6ac8a4701421dfc1d94003927e001c6ac877f030600141c88043098a1324194805700d20964052806d01fa131c2458899043209a4001881d0fea204c40b82b309f63504400426984b203f46158bcb0c5232fc4b4421981fa009c10c85d91856261c3148cbe8087001c6ac806d0bc2131c050809f12be280c6658861091630b43e488f3055e24f2002c007127e35640c1806d098e0014050809f12be280c1d188610f92242a002c93f000e35643bf8069014a060c002825900da03f413483d30512010c3928d5907b225ea1e9c06d01fa001c26383a307a625e436e891f07ae111c198880687a70ec40368cd506cf048c0a94269927e001c6ac877f00d2060c12c806d01fa009c021872507b209a2197ce7300d50a260138025129909666a081ae800b01b407e84c504b209a41e9872d0d8a247c226800512f2018c4d540058e2e17fc002833509f6204a134c06d01fa001c6ac8a3b006e26b410c897a84b3001c6ac806d0bc2131426585cb0142027c4af8a03074632cc4bd89db04d209744554183800e0d9c49f40a580da03f4003893f1ab2131426384c9149e02840528bc906c21e3c1d8832908260e4412c40a5948200dc0368007127e356452780a101fa1dfc4c08027065d01a6003893f1ab21dfc03684c50992060c05280690512293c4b180a107462604194802706c2290401b832f8d6224d403189b28513001c49f80a500d201b40c18d590efe13142648289142625644ba80a10746009c1948361142200dc358893500c62692144c93f000e02942e985cb0cae01b40c18d590efe0a241978a4712fa02841d9c6b7017a26ba144c007098a13242ef85cb195e0ca41b085d30cae00dc1978a3c843302f435b40a58a92131429b84c70996068c05281b7036206ac4e989e91b020602052c1a3098e132c50c81a9033a27e2034c06d013200942e985cb0cae060c003893f1ab21dfc26384cb00d22864190898105fa35441438a29019e08643638c7913f101a6003893f1ab201a403680990ba6172c32b81830efe0d9c508832112ea0a2405240698ba6172c32b8069065e25f2034c06d0ba6172c32b8183000e24fc6ac877f06ce0cbc0348a3c86cf13142648361076501a60db806d0132009426284cb006e17fc35886bd126a372c0678e21001209544ee8e0500d10a2605e8dec84bf072c5f2425986b60f4c617844684130c1c4ac4203813e02644ab41c99a8221e20d7c037006a27c20c1c0fd01f6285209cc1a30eda21e2042c027005225ba037ca03060e284a036c007039201b40378085127e029c0838159020e00c4053836b00b2068c1d48b390ba614fc2a38537098e132c264813f0272050422187550d360eb4011888b010e357c14485a5147e265452d897f12c228141a9809b0bb102964d789b30c5a2692042c06d000e3564201806f022a1c1443e805500ae0d843bf80a70062174c29f85df099613244448159004604fc09c8141010a021c6af843f0d3609643b6839b051227dc1b38a4b14a6265452d8a2512fe06ac1398025013a03e45fd406f800e0db426284c9065201b401885470a6e029c03780a50806041c1d6844302b10296429800680df167c0e4406d8392001c2ef85cb014a168407b806d1ab201bc20540f78c962662036c007039225b44dd80f71386009c26284c9014a0db4194839109f2177c2e589b9014606cc10488f50c921a844e281af08160d6c4a8870708f2080c4da818304aa097c4db80350d6223f449a806d0012032a12fc9bb13723b9c11282fb1379080e2a485e1098a14dc2e5816704b6099c101885104be213a104c9bb137206cc4e180a312da03dc01384c9098a0db419480310a8e14dc26581bf038a26dc4da8d4b006a08244e28403075a017c01180b901961b1c3648c031b262edc1388ef11311082601a89b9014625b4013844506b606bc38386c2814b1b4405240c7858e23ca052c9c913860d744b680a512a2) (q (ReplayFast.packedGroup 6 0x4ee02380310096043e2048d15081d03de01780310c02157427040df87de00c42fe80de819b1214023803100961024251845c814b1a845c8406d80da2082037c1ed165901b603780cd00da029474387ae814b011c018804b01490336036881b0276175403780cd091e39ec3d740cd819a207c2f48031008e01b4025813b07da1174204847901ee00bc4068811021e2f045c68802827704ec036806f008e00c4025840d08ba39e43d7413b81ee033440f806d00de011c018804b0b8e179c30087af1cf239ec22e848f081211e4087c80d1022202440a83e91d3903de066881f00da01bc01880f7090a102207bc0470096117473c8eb305ce0abc3d640df8906103a066c06f0f5e01b40238031009639e422e848b081101b603682eb0ec9032e0188540818f171c2ea840e814b171c2ea862508ba1032042c0311b322032037c12300db011c0228159130901ae2aa855b0f7d01a6404849d1019019640884971011010e1b082808083024400d801900ca019c2768e67068500e605583630782367c1a1402b9a0e33646d3400b80060c6477f40079d02001c05080970016017c020802b00710106016823280730be4511400d8c2a091c14e400b805a017c5ef800710c2132c2628cb3012e174c2f084c7001a3034048821d055200e402082351ab6002c73d89cf13b227541cd84e5018d010626384c919f5002e0018039099e017c04b800d0122001c606802d17be21842e985df0bc2131426385cb1ab6037c4a08e7b019a0e6c005897f12e201044bc400b80be30342e98097012239ec1cd8003099e048c0168bdf0172218412e800a8083244c2728932801700ec01e84c501961b0436386d90dca366c0b789a113ee002c48981128073001c2d18038801b001c2d1800d0073169452f400d8996001c2628cb30b46017c0168bdf017201041d883c30782010c04b80390252003201cc8610006174c29f85490bc2131c4d0899f130e26ac6da815b00561394391869b17a2269c47986f107360b6c681400d8996001c2628cb300be00b45ef83b107860f042f085d310c200f404b8003063214fc2a484c7046a00ac34d8bd1001a0e6c046820b00723bb42678cbb1b6a2754272872311e61bc416b819280731314420402b828a0874046400d8116001c1d883c3078217842e585d30bbe250429f85490d362f441cd800d0b4a290a006c02d00be2f7c05c800710c2132c2628cb3007200342d289fa801b000c18584c709ca36d4479871f001a275416d82d711090036001802b098a131c0ad84cf001a043c49940438bc2172c2e985df1282001c4308039012e000c0158549098a131c4fb89df1362265451f8a5b02b6010c18584cf09ca36d442389330e3e05140068bd1021e23ea021c123024e023410e8a248083017c0168bdf0bbe17840204007813e02842ef85e10406280c02f802d17be001c020c0d10189002600183191de5001e00183190bbe172c4c5840f005a017c5ef80030632152429b839f199627f410081010386226c6138cc6800701b402080f5004e0024003800308060ea41c8806f0696080c034806b00861b6c36e808512ae04ec4ae404380da001c001840300de0d2c0048203008203d41d4839102a6048c0218935010a032467380a5017230d44a7404380da010407a8007000601bc1a58009040601ac03484f9004e131426380431a82279c12c86b106a6290c326832109fe13f449b406b80de001c001840300d60ea2021c06d0082001c001840300de0d2c00483a90722053c052804313450296004806d0412255a034c06d00de00240a78069014a167c50e40a580d201b40048d5080d301b40038003080601bc1a5804107520e440c68068810b23f449a832e80df14dc29f80090b56000c003806f0c9e2662037c0a500da010407a80270012001c001836b0a7e131429b84c70b5a19246e3851d034606fc0428bc9035e01bc36283d701ee0d3c5098e2113b503de02089d91c422842037c0a500da0024003800308060ea41c8872d00de0f641a78a01060e2842037c06d001201ba052c00900da028404f8a02810b01b400480070006100c1d483910762021439683d100dd02163628537000e000c20183a90a8e0eb4036804101ea00c402f8e0317bd0106003806d008200244b985370a7e0c1c4ba898301ee16aa020c00700060d2c0368403029e0462004c0070006100c1d4836b0062151c29b8041075a02dc2d18009130202144bc80a5036e06ac4ba8dcd12e102960368009000e000c052897501f601044a68099004a14dc20183a90a8e0eb42d18981072217fc35e8de112d502960038c5d0005002600380030a6e100c1d4854700820eb42d1806d0bc2131c2e580090132258c445886118ba25744aa86d504ce2564272895304b622d2004c06d01ea001c001836b0a6e100c1d4854700820eb42d180b70062002435e86c5019e09546bc80a51846354a052c0070006002435e86c5010a01b407a80cf04aa35e420183a9004e14dc2a38041075a169452189e3036217fa042c007000614dc20183a90a8e01041d6806b898e0292004c537000e000c20183a90a8e01041d684c700d60024042895d014b0f6c5e4408580d600240368007000614dc20183a90a8e01041d683910086001c263888b135501ae00380030a6e100c1d4854700820eb42d1839100da) (ReplayFast.packedGroup 6 0xf5e0078c8087a7003c69c43b3801e34da1d7c00f09b50eb600783fc8757003c24643a9801e387a1d3c00f18450e960078d0e8747003c624439b801e311a1c4c00f0f290d860078e2e8697003c63f4345801e32f219fc00f07ed0cbe00787468637003c1fc42e3801e1dc2170c00f16f10b6e0078388856b003c5f042a9801e2fba14ec00f17bd0a4e00787808513003c5d84023801e008a02cc00f00b1072644c81c8850315542f58c4f09d22fa2135c66916f509a600785dd04a2093c0ec8c8084cf13042f982450ef509963468ac481e3177c2ea85db0b9a3b0a06bc0f101ad084632f821084b717ac27342598c1e3b3a11ac6631d7506c62f781b08467029c6ff4219834a1d4210ac4951801082607683a6840702f46c4402d86ca00b20f6c1a51bf5073e17483a48393181462a41b78bda34820d8c65f18dd064e30c8e38831b160470841838c4e34c20bbc6630ddd05be2f68c9482d317341ff41478c2a1aa203ac5690c020c9c5c68177081e003c19383f317de2f8403a83ae82770fb422880ca8057056c015410f8c0a099a07bc42d18d9038608080e101ce10dc06140118ac203343e384c704d6279469a8011042a2ef469d40e5801e377206cc12501b1037e1f686210ba1032e2fb840a810b02646f0406d8c4217dc664406b801e177460f8bf880cb019458882fb161901961838c3e809702ac675404986ae0c6a023c845106a0b5c41b404581e60362018c55d0a2238a2017c00f132d00b62188ce3003e0d1200ac26f1b0d004e00784890c0a099468885e30e8d00462b0857d07c214342d3400f80260044007802d0f7200540354013855e004a016c2bb00250046008800e802b158c33c80850d3e152a009c085103d003e00a800f0fca15fc04287e3005a00bc15d82af0f6a346c73287d70ac62ed2007c2b9010a003c07b8822801f004c042882b050e012402382970196021400787d1006201b43e14031801e00bc0f3822f02d21d7c5954013806217dc1c98015001e011c02280130092012c0cc828f0f8e037c03287ef0d6a2092032c049010a1a7c30e854b0ffa158c27c82b70092003c00981990f6e246403240df801e021400a87d30d3e0adc2a585630f6502162458a2b010902961768764810b17f409d406b9042005604282d10af2029400a860900d5005604282d1014a15e400a806b9d5e1e9c5e781ce802b005430a87ed0c22185405281e7001e157c03586a11a4a1faa035c0df00d61f8206fc2b7014b005405280df0ada1ef206fc7c30ac635ec33c81d90fc6032e15587fe814b005451587c31912158c1168d7b014a07643ff40a5945602142bc8015001e004c017804905b60aac3f1826103321fb413e87c70c2a390c413406b8abe181433c86a10ced0056035801505760ae43da4015801e00443e2806b01ee004400a87bf056a1fea00ac06b002a00443b384c10c0a156415a87e701961854170876f0fe501ae03585630c0a19bc01780311d6a098433c85e3121d01ae15785631af6076415c87d6802b0294035801505721f6200ac7bd03060052042c00f0f9d005600a8555021d00563ed802d005e17c400a80850f461a9c33984791cca3b2200ac02d00620eac30486130c220c846cc801500960d0440780cd8afa0a4a035c0a500d619e42fc82af0fe101ae017803100d619bc01687bd0cf232247328e8b0a9502960b78605005e2e6c15a87f6810b003c01680311d4e2f643e5857707561f32036c5630ec101ae2b085630f7500463028966801f004440a800f00620e4a034c61f0a161942008c0110fd200c40078d9900da20340348479189e207c05280df10060334408837907d2118c35687a91d8d01a6016811e802301ac3c98b7f0fd201b4008848f1d8d0046007879316fe00c46cc87e9010a01b4023801101ca01a40368031001e1e4c5bf802f0ec609bc5698abb0a16133c56c406b8fd2003c0188d990f262dfc035808580da0214034c0690116203425087ae810b01b430a867d181e02142bb880a819b0334406408580da0b8c607808b0f6101ae3f4806b010a003a035c00f0f8e062430f84c700da18543c98b7f00d63b2c066c493102101ae0368615001e1e6437f877504860b3413a40658f8e1f02007c06b1006003c408810f0642033406f881f07de01b440487e9123a04343de87f700ca1e8c3538c4f057a11e475b87da80cb01b42bb86091a51003e0878557064217ac0368609098201ac330800f002a117c1bc8147088a0634032838f101215dc711879f0f4e1e9440f85830abe1d6c3ac8667039a18bc2a884fb098e20620c6c0470096043c190814708ba0fb422285570bd601b4304818d0c5e1e2c3c287830b921a9c5bf84d30a56207c2fe81931032131c31387e9123a04343de87f702d231543ed419380da303c24d808b0f5d063627c84fb192e20620a3c5eb00da00c42048479028e20240c68bc30f121e4c4068b7f07da10342e38193103219fc27487e88327011c008833f1daa30ea0c6c06d0062102423c83790c12207c2fe840d07ce0fb4406849308c61ab43d4868103070b343f441478062102423c83790aee1e7c723881f101a17f4414410f81ee2052035c06d123a00b401883ab021e00bc5c6881f00d620243de8147027618140b7c2bd0fb5051e23c84810e962042087c0470062012c2fe8487021d))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c5a1464786a21cda092c1250c2a2a9c0978aa28c7f191c31f85e4826b04cc09a8aac8e7f0c145ac4125824e0494566426f84de035a023c0471d4623e239bc35f162d1cb6571813115691c961b48dbc89db13b434046318bd618c2391cd1d1aae16aa38fc3ef08151c5e1ed8090855720e415588328e2b17dc6224707855e3a4235bc28d0d6d1c16734810e8df317342ea86508def0ffc32843e187c60f8402c44938b221bda238c3ef092611c237bc59901621182378c563090f076433684868ce719cc47b46cb8b221b2a377c56317d51b7629d85430b5917f62c08e0f0fa90c7e2fe831e8c4f189c64741a7836a06b40d38b268b6716cc47346d18212301a365c5990aa115060588540870715841c1832e8d930dcc1b785aa8d8b1a84665409f813e0264536434d80060d641a68a4084770a0c4644239847208ec02c423d847a08fc02c46c38b02398c1e646bd8a2228e235dc7d50c92158475446b78516016235aca451b550cde22784531b850c2e185834d066d09a62f0826887b312241ec41a198d20682006c2d700191aa63318e7681b303f406c40db81da036a2e8c0f50ba1135e0e284d68d4b069471546a18b021be20e7c4ad039d0cbe2f1832e8cf32ae453343f587ea129423846738e7e23722ecc6251d0912c625886251b5a05146d9406580ca1762249c4bb1d9a12f21fdc49310ed0bee17d8b4316ba0bfc58540a38146028404f8b5281472c140518b18834306e41fd81a08b6723bc23d88f6825b19cc2d98129025a2a92339cae1156604cc58e42df85be2b9455b813316450b7e16f812502522b6a31bc4d9164918d604d809d16a90b7e554812d15e9084e1d48c1c83330b7c109416182c206621c0c38118d517761818b668ba7174c2ee43c7878e20122ffccd50231177e2ff8ae68b672bcc0928ad6863f0ad418f862c853b17842ef829c87f7092c08741bb80ae33f20b1c1bb02c5081e29b8549040d0d961f783fb17aa3b621a3c1f303f61542183c365068d0bf631a85b30c6d0bee17e82fb060e2c3a17ecb4905fa2c12333c1fd1bf91986021840e8c5b008c1548316804b009c014802514c507fe00181ff12ae281c27489d08c07358c190429d818a0a72019c0330c051856092812b025a2bba308c0bd1a3d180e01b8035157d17fe5838125158517f61d480c483bb14f40ee81d518f917e60138d6c8bcf2bc40028aec8bbb2c1c1818b448bb72ebc71282ec8bb32d1458382fd16990d0e1b6830d008614241a145d3860a0c04586434181ea174a0f0c1e114c1036e05d80da862714e41a08313081d15ae07a856b019d05761d4802302ba30722e9c0f901da2ac22e8c0ef01fa29fa002c0370009038e6f780e28b9303fc0538dd483df07bc45d45a38ee632a46734577820611722b7c68d0d4515a658583011609152e0fb8e5e8a8f2cf40d38b448a830e5403e453182060fe2291c3f906e6310a28fc627087d0a16142827701e618ca28dcba902b2041c32a41438d26050c34a431f863e008a109c18b093e0cc4109450d87d21cdc5b643f78d3e0fda006c10b001909ee08280b501c901ae2f0806a842715ec13d82130e0214c4649417f82be05fa27fc35b0ded135e26b8e1d1ad113f605381411b3a0f2472644fb81620da46f142538032094a0b1c1630339124e249886a89db1854308861311a907a60f48845125212544984253802e094a270c1bf00b1124e249886685bb366402180de83df22c424988ae83d307a4756883e83d3126c75f406f80de07a40f78a6c80df01bc5354047808e0b7427044e983de133c43744e78c42335a270c8df05aa23e226dc61504e913661118a570aa1134e439810e89932b6c6968b68894312b467c438d87160e32200c04d051d0f9e16582450cc60fa406a877b0dfa32720d8c181021d0436245810d128a04340d882e5855e23e20d8c10d0916251415c82bb117638ec43b410d89420b94086848508020fb41f38489064211e40d888af11a617c430a82cd0a3d06c6309839309a617bc0d88edb114a235a250c4c907da043419084a105ca10041f38489090a11e41c984d30bde313c3c98b7f1d5e136429188d689b32f8c1578ec70926351444a8e51107d134e496890911b233145ed8eca89930b941f682af073623aa250c6150c26234a172c48b091212141f683e70bc611e4493892f121a184c251837909421ab43d48e470d0215e415f889718262402086c48509160b9424483e70bc60fb449384a308f204343d1874d0941128e249892e894324bc5bb890c821b1824497849313361a042bc82bf112e304c47b810d11b90b9624283ed0942248430485e30912121423c84c91d5e22542518c13057e0b947528680899317a43d186a71786241a251c48511de043446b44a18bd218241f685e307ce122423c8c510f12126c41e890517861e4c5bf84a111d6392c757889089430434469449d9da6102a24bc4510641123605d8d88890f0a9c68285e104a20f5a06cc0bf082e0362241c1c1021d12061b183c11c3111f628588c488c7349c190446180c201f2226c5d518c9112e1248602889314442d3444386f2391a21bc61d0ca910c60e1828e885b09c465542099b0a097437286c70411003e0078c2687ff003c28d438d801e0e321fec00f0ed10fe60078df887ef003c26c43d9801e15ba0bec00f02f9) (ReplayFast.packedGroup 6 0x14c0758a9504ba033c36086c70e3a1b946c28b370336138c19a835116ae041c08485d281cb0e741b48a0b016218fc29381e71bd20db407281a3166e2d140ad825702d61b943638e21152903fe50580b1073a0da431f854103ae131c29385211746145477c8b3717ca282c058839d06d218fc2b182e30a3a192408283fd01fe098415546499416147459781e7152a082456181010ba518fe230855d1c6918de6bf8a57098e332a07fc12301fe2b0c573813319aa0f0c5ac41db8ac6076a1eccd0507b1145e02a8c1a87b3076403d83d9199d02be05785168c5709dc315841e8c2b030c48a451b846e19a430e869f1c261d942bf84d90b5902ce28d80b31df917d661a8e688bcb030c0744509893e223227ac2f3170503062fa86210a1213d42148650812b03a406085e480cf313403380948bfb18842fb83ed050904d62f68287085d04be07980bb19bd0496092812f0269001e19880068be718146b945e59a5a2efa2f0c56305c5176e26085f3005d0cfe310833f0391019e033829c8b970fb473f45b1977608a426c400380061cb20edc00303b5163e001858e86fb000c1be43d780060f5a1a0c0030681169e001863e8b2b000c2ca458580061d322a8c0030bf90d1e00183468a93000c365454180061bba29fc0031a79124e00184928a6f000c2a04523800618da1e3c003078d1476001866681c7000c071450d8006176a0f0c00303c1136600184d888c3000c23040e1800603821cbc003072d13a60018e9883f3000c0fc426b800609aa215c003085513860018bdc8997000c3ab44c7800634fa262c0031b29122e0018e16831b000c0c6406180060182212c0031b61108e0018dae87cf000c2d840c38006030a1ccc00307310e560018394869b000c592432f80061dd2191c00308490b8e0018bb4853b000c2a8428580061792134c35d03562f2a103c53d0a8a169a0ffc323030100ae2e1802a83e315742d541c5859609620aec15d0b0906be3c8800301521ad209bc003049234f45be4135824a04d409b8615154504be0978136830b13842d7400b8912002a09ac1290269002602a8008827b158c134413983e21cda07dc60f050900be30d83e68057185c211400b849a0cba004c0570a45001e248850c80070024245802f000e002c44c802b000627cc171402f891615242f085370016081407d8185005d03ee2a48537001608142f084c5099621cc017cc1d0ee1002e08a80078916001c0178899001600ae36a8206801700bc00181c71bce002a003c48b005e13142658cb3000e22642f08c1d0ed5001e2f0802f098a132c65984e9183a000c2a484c703ce240c14e800b027a06bc1a682370ea61b4409c8007133a25b44da89bb005626da003cd75000e03ec2fc8d70805f15242628537038a00bc102818503fd00be77281c50a7e14dc28e8185038601c403b829d00161b24017451d8a9214dc100853f038a16ac1cf8cca838b000c26284c70b96071428e83730015172e77285e1183a000c6b042078bc2043c103876a89d3000c783800a874f02dc1b783a6830b178426284cb030a1db45df40038012000c27485e1177e045468d889914561daa001c4e9000602d42a485370b960414005836f0c9a016435b82e30cee070c44c86488007000c004464984021daa001c89909d2002c2f08115000619245df8d1b09161daa324c4e908b20b8a001c53f0a6e000c32485aa800713a408a80030a9214dc10285e1177e172c33b876a8007152429b82050c9a193c3b6800289d328ac00584e90ed2116422d88990daa1784087823d0ed51dc644c876a89d31da426284cb0bc21dc460e8cb3022d000e00184c514be259427489e28ee31da4005810918511da600587690c9a3b923b4c771139503ee07a80fb12e906be43081ae83ff07fc1828207000613143b44771860a28223b7c4b905d212da3b6c003063214dc26581c318f91dae425885f114d1da64da895109d2272228bc1f70a2d1d8e1f78c590e3d1cb62bf8e0f0b59151e154840a835306a42a3412b8e5a04c40958adc8e5b2aac0938aa08b370f0c5dd43d78cda1cb42cd855083b7006400b81db07ad0d8e1b1839f1a991d6e2d685af0afa14721bec37d0bf917462e3875a88af00243b1442f8c1232dc319406d80da142c31083ed1b3211447684327864e180420644278a7a245a0d9c5d10365069657b8aff034a2be21a0c42f084d009e0138029150506ce1a081b301e629ea0dac1ab036a2cd222ac45708aa0162163c2c71d411d9e17487648803013c2004763872e10221a4c307069111262ae8448869330841a447618ae60cc4649475f9202239232ac6050ca91d6e2ea840c8c5f17a431746558d6e19523aac6090c2623b2389cb6d03161c4a23bc61b03160b2460b84768ea3161c2b346f586f61bd45b6406b8b0601aa3a3c5f10bde22ca17ec275031213c427c82fc8e5b077c689456984fe09141648e5486070c0c2b4416583c6093c0b2462d8bc61d1a16dc2db0c5904963968125161d105620b8415155d04de09a8adf026e2a7a0d9c5d106822a1a0d4c1a903662cda3a6c6051d851d1e1d18bd08e830b3c16282cb11010aae15582af057220ba289c5150a26016239bc15f1dc50316682829f03ca0314011459594ae16742ca8e0e8e5b049439644e187b616046e88d5686db0db42704303860a)) (q (ReplayFast.packedGroup 6 0x2ac291419b8c0a092418d8e6e832b1d942b1851b05d90636213827b1cd506166258684830715f4287819518ed027e04f8b05013629a2081c5450a7a02ac1a640e38206038a0acc15903061a3434481c907460a820c1c57f03062fb42b08c8b0cd2056434f8b7d1cb20d320c1c48902b2189434f844d0376353c5be4159849219a40c181590c4a0f9a0c1c2490c0a060c312834a830732842bf87d50ac216a42d6837107c60614124860505d2060c5d6818d16fa0c9c6dd418d811e2efa0c1c5d5173e0d840c1418584921814334861d1a4e1d940e4865506460d843b741598ac231d417481850c3a349c0e4838106c205620c2c2491cae38ec7308b8f177d060e2b0866909720e042a841598cd2349c34f85510971053e2bf829c8267122463241318af2083c18084da825f1cfc59141139b36336c0f640ff8d3e0c8206fc14901c1030e2528bd50c4a19ac22885f7065e139c06f80c30bea0d0c242871481fb063435d4081992e0dcc5f381bf07da12fc08180590102020c0c140e581ca02b407e84b51a4e03d406d858b0d261a6467985d5057e334c19080ff055e23cc4438eab0b6605f426a88f081ff225c1418eab11ee24f40be8247032624e207ec06301e903de28384f081eb2e2407a82ad055e21d207ac0ad10b60aec05688f681e70abc42d40ef999604fc08b40e58d3a12d46a385c70abe19da06ec0b100f9036e5c488dd015a036615788c8819f30c413e8bbe819318141d4828481730ba415140ad85d234cc2eb82a2811f06ec6f34085820a0a3a03ace530e89018e2448e8880b70c1c67b865080a7157435e404f815a0562026c615086631b201bc47f006d0126242871e808b0fbc24e840f1b7a376201bc843006e0abc41b4041891201d201bc0371c7620b423f82bb108500de01b8c05108500de15c8830806b121417040158bee116424e84090df2097c706400f802a2c1c2e4803515862b9c0988b4d04662d140998b59001e2a5401b8a6f1bea35fc5a88225091a2cdc36082710d9a389c6eb8b56806f2a5400a8b070b9200d45618ae702622d341198b45091a1b0436386cd006e036c2098015160e1724561803515ce04cc5ac80a7001e375c0ac8b5700aa389c27e8b50806f005458385c9006a2b0c5738131169a08cc5a2813316b2003c1388b37044a166c0dc8b550c6a2cbc0268cec806b2b9c00a8b070b922b0c01a8b5701e602e454a80c90d821b64020841916a2104c01b8b59001e0f2425c845f0226016c75e4041952a0054583803516ae17240978ac2806f2a5401a8b57002a2c1c2e4808e806b0054583800f1bad0056573800f029e282c00a80a101322d54537811b073e18da00ac0370c222a52007cae701ea2d540228b07006a29bc00a88fd001e2d5c0728ac3010a0e442408b510832037201ac03501ea2d5201ac0350826003c5ab80e51586105c5ac841916a236445a780150dd612046fb83910612012201ac0350dae1cc40078b57008a2c1c0728ac301de048c57384ff16aa033c5a78357088d00d60728ac30246014a00ac0e51586048c36780530d9e00d45a680e5158601041398b37002a1b6c0078b57008a2c1c07781231416105c20c8b5916a20f2462d8221044e013c21c8b54809f0e542404041808a2c1c0728ac30246013c5734035801e2d5c0728ac3008a2c1c0a58ae701b22d6200ac045160e29bc04c86db01ca2b0c0778366801f039456180350246282c07a8b55001e042454a8b4500c600546c38b4d04e22cdc11280410ee6052c5a8841b16b101060558481078215840204063952a011458386cf126a018c57340f581ca2b0c54a80bb008a2c1c05081231a3d03960a28b4d008a0be4583404f81de330a022c04f0b922b0c01a8123008a2d5c08380a7001e0fe402c8b5516a20dac20d8b4f06661c6436b80538ee62a52022cae70b922b0c20b8123017e011402986ce806b00d45734053926a33bc54a4035806a03940298b0681cb00d409185c901722b0c09f8b4d04de1b3c49a82031529014e0a7827d0ba5013e0a08b58806b2d1407a8b0701fe2d5405081cb01ee03f40e18b2f0052013c02b805305122cdc01a81a30246039460186df087103fe5a281cb01ee015c07f8d4d0e16160c62d40ff968a03dc3ea85811aaa332a067c4fb0b02033a07ecb5b06ba0d641a98b55169e2d4427d830d030903de5a280f5160e29bc04c81c3165e00a4027805700a60a2459b803503962d6c0d1812301ee2d5c07e8359169e100c08c40fd8246068c5a2804f00ae014c1448b37006a070c597802901ea2c1c53780991be6039458340f781fa0d7c6f940f58b922b0c0e18b2f009e015c0298289166e048c54a825d195609cc09f8b4c8173172456180bb1529023e5618417025d00de0a780370bbd01361ad834f06aa2d5c5a88b4f079210a429c403781ea2b9c07b8037086a2d442098a9516ae0d446d14037824603a407b8123002e02e45738127169a03fc04783c307922d545a88037033634b40738a9516ae01340468225035236da0cdcb5706b62a5405c819a811f2a5405c801701ee2d5c091808f009a02ac5aa835b01ce066e209894881ef048c07b80f481ff025c050808f07862d5207acb5902522b9a072c0f51529033e1de8a0b01620e741b4863f0762079c263851d0a822cbc0eb80ff00860ca45a8830901ca) (q (ReplayFast.packedGroup 6 0xd6458181ad045a082c1178e2d0dd21d24282850109c6310401c862901462c0c590802906b208bc71686e30322031c0168b1a818f03e4544402d863206b45898b0305222c842678359005209546cd8a890dd21b8c3a481910a0203b42718c41005a2ad203ec07d018e2c6404e8a68818f028404c8a7880fb01f462d858100fa028c04b818101422934063418180fa028c04b89c7018f316c02f8e5d03ee0d1c1c2821280fb028c03e8237036101f60518b19043a08dc526821f013229e404b805f00fa085c1cc8b710b42158414e837f0752122c1cb83a10436031c52681808363025c050809d14d2017c03e83a11646028404e8a6900be271c2c180a3042e158414e837f0752122c10d821d0b42271c14e8399072e025c0d880c78d46031c75c41b1938e060631d864d0d6e159c1ba83e716e905e62c181e080db349c259806c82d3043420640af849202c40578427054d057e1248bf30c0a19b415182a71a0a0ecc2a781790d220a12057c249183a0a9c0ef80af022d02c605882491dbe39bc0ec85450a7a02c408d866d16fa396408b839f08c102ae3368a570156132c04940c584923b7a05bc2490c0a19b41cd8284816b1a7c21b40b181620a345be40b181620a2c5be40b1849219b42fe80b10c0a02d405b85a500b21bdc1b485d0816b092460e80c507c202d402c83ff06d20f741c9815f1cd639ba05ac0b502d1057e33683b302be38ec0c0415f804200640af838f0a91031612486050cda06fc02c836907ba0e4c0848361050a187425e8e51054e38ec12081e3018a06c20dfc3df016e04241b080c516f9042625b876f0ec90316124866d0b4e14fc06240b184922efc1d380b10c9e1934062ce6b054d02c61b78249177e042460e81c300b202c41d386050cda370422e81c5068207e4737854f037e031463a41bf837e0c5a149c1c7090509ae11e8e44820f0fb4135404f970604fc0ec82a703f20454027810717ed013e02781f8851f0414218427b8c3e2e9a0fcc1d91d81053e334814e81cb1e5c31180e4806300c4041815f03f238ca137c297180e070c10042698b7a2f32122c57b048905e623482928127024c2c0834c80a318140bc401580a2005209bc66d026d099e14c875e841f093410740a9879602a2070c60101c109962f5860a8037008400d406b8ac201aa130c37f1a2d030e33680c2801301440044081810234aa12fc2a9063d095e6198456848b198c37a420f89120e0a054c0a9078d080e22c845b00b10546101866f02a20af415988548407216446682b1114103861928513172d01b625786690d3e03840364103878a1364081842483ff109462d4129825218420f8c3470d8907b646b88ef05ae24c20ebc71b0639072e08486b708b9071621983e6837f00840ff41999b5233fc20c830a82d302c408b40e18bee03844e640ff85a60b2c46f40fb82f60162015c19901aa127c198802a81e30b641bd8499021619942df85b50b76170429740e78b161382068c4951921029e0a680a70121030e1f982510509020e28881f0809b0134041869d11ed013633480e711d639e431280370186232407885e907da0134477852b0f321bfc3ac8c83088a0ae421e88a301a20f9c12181c481e3118c061c0e711d639e401b86250cde020c1c8848f095e129447488ef0b6603fc2ac85e917862f4c3cc85bd0eb2030c11d8632818717a45e187990eb21bfc3cd872b0ab22f4c2e185bd11d60fb43fa87f911920ddc14182cb1c2a030c13a80fb079e09a2073c0e70642013447780f11782124404588e881cf1a7c04140df861e0e3c18a84068183102c0b484088107039c30e8e13006e03045d988eb0b1a039c5f880c1095223bc07385f701be0304073858d0c3a1a5415f8bf1037e072c22d84590472020c1e185ae83970fa43318069086e23cc13e861711920354451824504ee1bf413388f0837f0304073861d0396194421b8519051a06fa0e5c0c101ce187422d8459037f08e404185af0ca606ae1ef86b68107020c1ff41798caa015437b40df87ee039a060c04d01ce05e4479858d0c3a1a547098bf10cd20e4425c80c107da17dc4e6845101be147c0218d9882f316340738bf10c3a1a54709866909c606ac0bc84b907da273422880df087e2f246cc417982f2163474988ea835717dc073417981ce187470985f70826138c30e86690bca016c474833115aa00dc06a88c881cf039c6d288f681cf19bc02688ef064205e447b88e90bd239b40734179864223dc477808b01ce03c62f48c09006d039e07380e988fe23da073c3210ab219bc2c683910bd223ac73c86970c4a2ecc5e28695091e0afc2d987f90fea2324477823b006e23a45e1860f06f22f4c1f6879b0f32170c39586ff0eb209d407d8e15190606ac1af8d670185007e63680e901ce03c42058409003e015463140c39906071422280d1087e0cac1da404d809a23dc2428674809b0fbc24284a10cd2030c0d086051a1a12740268037064223240bc84a511d6117406a8109119208ec1658265159105e624283ef0c0a12746868473075a0d941c6824b02f21894047810e834319bc75540c38cde3aac1c388e9094200dc06188eb0c3a17dc1f784850cd21614464849d01aa0c4c34f80cd1a5e2b5200dc5870679005e00d801700e20e920b1c1a1174e075410081630be506e61048afa8353) (ReplayFast.packedGroup 6 0x4e2066c625019a219c73e85d7030a1a2c62b41858c3a0c8431288d3050603344338623124a00dc16581850d1e0b9c448818b0bc2065c59e82911cb22ea40574197833e2e9444740cd8c4a0aec0b540478bae395a022cd0d19f2376c31c81f48013011433d861304121a0402386130d02239c07485ef1c6e19ec0f68613181e23cc30f850b0cfa15e444387c7032e033430281fb001212141d684ab03ea104423a4209882635142478cf8808b03a43d186a711ce18142f78bc30a5611e402288ee83ff131c443402b831615d401541fd8c4a19a41f680c9067612c20fdc657009219420d4c1a90eed07be17081de80e70fec15b81ee802712240098073023d07e62448e7483570bc427482f2803b0f740d54019803200740ae41f78aea186472041f588da0e320f9c1f310b60aec07441f3855e03420f8c47f04cd078623f867283bf11fc75541dd88fe16ca0ebc47f09a1071e23f856e838b11fc25141c188fe13ba0dfc47f1d3506c623f8a26835b11fc32d41a988fe27b20ccc47f0d45064623f8938831f11fc449418188fe21ea0bfc47f125d05e623f88dc82eb11fc45c417188fe24f20b5c47f124d059e23f894a82b711fc486415188fe246a09cc47f112d04ae23f88a0823711fc460411388fe2142081c47f117d040623f886c81f311fc43a40dd813624aa06bc25100450126322864d0091034623f8e94818f18142428763023502fe3958c7a817b040c2d840a396de2c8c17f800e813f015c473409d858a1d04165804d1185025e2eb8641177d02461708c2d08d60e2201dc663007502365dd81791be1001e30b800680fb080c065405f821a102202bc04d110d012e12581750be500ee12382d507d214b406883e91d8900e62f6866307d215a2016c12b15d2396c584402999061cec10a400181f2027400080a300be00a40fb854b005a01f43ef8186805b000404e80a3138e00b45858001013a028c01481f700be152c0e080f9138e00e401d8c3902fe2c0c063821f043a30941cc8b0f0aca09b40a8403b9bd60eba01ccb0b00020274051802903ee271c09c80c7043a059a014c09d0002028c01c8ccb03e607ec02f8097005202444e3803b0ada121c2a08eab0756043a01dc09d0002028c665856d03f6017c04b809100fa121c75540398002027404b8029014601ec72e80970002028c04e802900f63a5c5818afd16161f74000809d00be025c0488391076202340918b1901f22c8401c8ab5028a2c3c13687090e5e0f4201cc42d151100a600080a3013a271c10b80391996122c04e80391996158457e80f9164200040518217013a087c4e3803919960e5c58984cf04362c0c26e802909e6310449b40298002027466a8afd01f22c840518217043e271c01c8ccb072e2c4c26780290732025c5cc853104ad00e600080a3043a086c3d5402d9afe085c66a8237007100a600080a3043a2c3c10d8b030416025c02b81c7013e02fa000c0291606027404b89c700be000406e818f0e2d00060f3809d03222c1402f89c700f618dc016810101ae012c58a8ae315fa048c07c8b21007600f4544811b017a2f1c36086c70d9a1b6437281710002133c0888b130536100c5878b1b028a36a455a40d782022bf4016809d00f6079c07c8b21007600f44e384c701ae05c45448ae30dca1b1c5e3410183222c1404e89c700520404581402d83222c1404e89c700522c0c0168101835a089417b8b0e805b00b457e40d7899a133c3928b12817f2bf43ee8112813f09b40808b0b038e0162014c09d01f2271c02f809f09c6310402583b900522c1410f8217068e14da014c09f01f2310404e805f0096160c116809d00be03e404f8c410096138c44583b90312271c26381810a6e00a417d409f813e066405f8303013a316c1de805f0096271c0f840bf83322c2c04f809d00be271c05f8b05042e087429b8b0f03ce07dc1368afd0fba086205fc20b03322c2c04f809d00be062401e89c7045a06a429b822b03ce02fc21181fd15fa1f740ad8ce902d502fe0a2812315c62ad413880bf07aa1b4c06b41a9845a066411182fa805303e401481c303b900a607c802915f9066604f809d012e271c0cc859d035239740f981fe8353017c10b82370a6d066604f818903622c3c582809d00be03e44e3802915fa2cfc0e181ad035216a4091808b028a2b8c55a8d4f017e046c58d836309f62c540cc8b1283632c1404e805f031203e44e382bf00522bf40e181ad0f562ff470381dc835b017c59f8c5b009607fc0fa86c4813f02744e385350a8a160c0ff409d813e29a404e8b190323169459140f981f2167c591418f80be089c11085368303017c11482230a6d0406139826d156a0404585416785ea2c3a07cc0a30b422c8a063cc5b0073122c665402d84ba2a22014cb0302b608b404f805f014600f459080291626381c0f38039005a082c1068d7f161e051455a8209151100e6116809f0146017c70381e7073a0da401f89c70dda1bcc37187190d4a13346ab80431b7a0c2458a8c41066a0ec42638c5a805b340c0c78b1509c6222a014cb21160608b404f803b007e133c014802d03ce332c1c88a8915c602f40eb402d9642133c18c815b02ce08b404f805f014600fc01e89c71c5a1b8437486b90e92340c0c78505162a138c31482910772012c30284df098e21ba014cb21099e)))) (q (q (ReplayFast.packedGroup 6 0x12e2ac8063014a027402582b9116e02042f48bc30f262dfc45d88b10c121d2c7578e490dcd029605281bf001202ce00380b6814b00240ec82a500c602943018009014a30b4121800905ce0afc15c809d1156018c15c88b70bd2012c04e808117861e643ac86ff113a21fc30782751c2a06240c584f909e222d2052ce3b00110276004809d02b2002404e809f8492018c0cc8edf015d027600483d9037d0206455847b1161018e0048081049230b400480630102027404f8561016239bc2a2854f03c631d40d580a5015e16b47278b7c814b15840588249014a020c2d5864b09a50296124829307ae055c03c8116813b020403180090576029404e8857057e0b241668ca510910296040800918960afc04ec0090102018c04e809f9ca2314a04ec00901020924031804b057639bc61681e303ca098c19f87c707f621dc276886300960aec5ed886a8103002415c81bf0ac60f6424380811156012c15c88b10f3e22b2040c2b900c622ea03dc23f1179018e00480070afe1a7c3b282e900c6181405780b30a7a39ba031cd27091e0fdc0258009057222c40df874707b222ac5c5806d115d012e01a800983421814383817d00120fbc242840f093a34646ed4009855e23bc04e82af00c61224473879f0096043423c81a10e0e05f4004807b091e23a416e88f1064202044798281119101ee20987070ac60274157848911ce1e7c0d0817d00962f6c7638c0f0d0623cc4438339182a08dc0c1847d022a06643ad8e1b025d00263838563055e018c24488e7013a06840be804b1a8a2f6c607868311e6221c11b800913ca003c3aa82f70d010026004819880c702740d0870702fa012c157809f1a8a01ec031819900123a245fa84b7058e38f45b5400991ce2f6c76388cb0012231a031c07b055e027404f8d450342012c383817d0c0a29645b984b700c6076c473808717b6103c24e86831b7a07fa03dc2af0e0e077403d811e813f0abc0d0804b0e0e027430283ed18c204ec24e844508a6066411e800f05ee0c040528671013d02965b3875d1bcd027e19081dd085e3a245fa8e9e813b012c172404d8bba2c7a025c2bb055e216c0258037014a18942bf866903420abc0be83e700ae23c4464809d0486092c473809f00da17bc026832119ba0bb411d88ef1bbe1a6c0c983790a5623a424788f30f3615ec05f8626814b012c0d082af00ae239c02680a5064200dc47585e91812031c477408787e20fcc0ae82a880970abc02588e70576216c02bc07b0912047a025c2af019a039c1578057034211ec025860506421a7c3d080690a9a232447488f30e2623aa025c3910342181415d82af10b605f402588eb0966049a025c2af03420aec42d817d11e213042f4852b0f321d643c986290c0a197c1f4860d1cda1acc4748243010e033c02582a9175a23ca093c5cb008620a2073c2af088a033407385e90a561e643ac8c831191039e15780cd06421a7c3d083f70a9a23a4478893b11d5033625088ee817305ec10140a78b6a31c204ac007191501d603a85d9057639f443340758bb205aa015c0370056011e12a81de805739f415b80f88053109c2208206800f175c00380b9006d001e014861d019a175c0158c57008e1a241e9800716fa180c6098197092a2d7416582cf1105001e30e80470d0e175c0158c57000e11142ea82911cb23a34150813318e602c42f98e5d0a7a135c2d540478bae00ac62b81230c3a011c03a8c75052101d65be8603161a2d7c0938aea808f380462f803996fa06fa015c123000e111430e80cd0c4618942ea85c70d1600ac7008cad081a317c3c78b7d0c061622015c6910d1618942eb8123185a0b7c04a81be805305e431181710c3a0c8406685d7005200dc0e78e8302fe395c01c40298c3a0c840bc828300520334312812301aa0b2c015868907a605fc24a8b5d1a5a2b32015cb5f1a5a2b42014c1790c4605c406686250d221a2c17382e9006e04e406a802b0992054424a80a6800f011c003861d06420334303807502f2035414182cb042a00a439e85b90e0501d60668007092a187419086230c0e17a45e0802911b6233c03a862f04ca13e40c24075819a18741908007092a2f042f48029119e188c46d83e90c0e1e0c39982bb083a215c19880e711a1011e31185d7008e05c415d8c2d10e1011e0238075014f0e1c0bf4075800e187419080cd0c0e17a405380d505060b2c03a8c830f061bec13c818b070e3a3c45840a7870e235a023c4c3000e187419080cd0c0e029c0bc88d711a217a424f833104b615cc46c8c3d119e0ddc0238883076e1ca43938759042218cc42b844b0c05029e0db819f014d06de066800701aa1874190860702fe054424f833104b610840c88739187a1d841bb815a833f001c165861d06420a0c06680d50c0e17a431987830df61ccc13c82590316170c20f8e8d0a11029e30380cd0c3a0c8400380750bae05d415d8c2d109901d603a8b80800f188c01b81cf1cfa029c003817f032f0aec43540a782e20aec4384007819a0fa4331861d064200dc0568e7d032e3a0c2618007036e22b2003c6250c3a00dc7418603052239f405680cd0c46171c198800708f20d245b080a716c5065e0bc82bb10ad06163ef88d8814f187434586870d1218942eb80ad1cae2f4429e81e5014e06ec2fd857704821b2201cc1750072) (ReplayFast.packedGroup 6 0x61c634858f02ca02840f2829f00b900060f484bb003a19b401e80ab0b2a165c32c8d2d0002028a015c053037d0076029803900de007433680fd1bae014c73a401d80e2375c038801d021231b4015401d821219b403880e300aa375c00e40558c9a2df434f81090cda01c407186430c7200dc0298dd707360bcc142806b00aa07e4096407180a601bc01cc64d007101be0298c25005206fa029cc2d004a014c693813d00da0422029c06f00a62e0c37881d90ac601c46c6820480e31bc461285630cda164c26240538de22e0c2b18c2d0bae009471d80531b1a3342037cc2d027a076403d856309ea2914265404b8bae178c0254063893205fa014c0b1005100860ea8563046e08040bd846f002e01ec3108455004206743d582f1029605141a240218c0a0ce43e3850b0d6e008202ac055056e018a02ec2a905b6101414240598afe1a7c30e81428043195c13d87048033008400c403b83621dda016c00902f1009e69384b50d3e19a4052401f892a042c1f4860d048e00ec06a82d502da1bf439a862a8007007c001869119f1000e02e84851822007c2ae84a10cd20e1c344808d004e000a00fc48505c2017433483ef0c020a1402c806f094200dc2428387187a0fdc00f807104a60a443018ebd005901c633484a100e21a340138dda80e312141f78473071a035a037c48507e9017667c805d090a12b425485fe80bb33e4256857f07de121403785f700ba103a037c48519f212b4252857f18ce102402ecb3b1bb614ec1c58d190a2e1c8a013c53b00ba009a02cc3ef071a376a027c78f079a1a846de404380863b5a026c5cd0bc617541f68a5c807f329c00e403d8b3202aa015c2df006d009e52b86dc804b38ec01281d91cfa001c2b1814f00f6009c6d08b9e804f076473e856300f619b401380950125009e0e38b82804b002401283210c12009c0158eaf007a00dc0d88b92807b3094067402b804a0c8430487a50eb200f40958b81088a00fc0158bf7185900fe148803e807b1e94148803d007f13d40cc8237009e174a01ec025059a1bfc30183210c12009c0ec807b0ac6309401580cf185a090c13a818b007a01c408e8ec119a20554056823c807b309461685d70b9e341437887590c120f64066803d0bc215f40818b81088a151a01ec1c10a86037c188844509ee04d4081402785c200ac04840258012059c08d83d9050e00940cc80270ac6076401e8b67020a09ba01ec1151706305401582f2804f0f640cc8025007a0a440158027046e174a01ec2910099009e0ec807b0ac619b4049402588f20b840eb400589120482000c3db000a00dc00086f101dd00060008005006e039401240058246000427582de800300140cc868b0cd216642d2859107b6167c13e82bf05220954013829518be353c0758059006e0bac06d80f507820ef42128e09039a058408b803f183a090c000803d034a069c0a9856b0dbe2a4c53e8a8b194606d2000c43b03ce000202cc1230179009e00282910162001414881990cd2166401380bd0cd200ce07a81db03f9009e00281990d16167c0de865d052216640e181a304aa19a413e82bf011e0f041de82330a1a022c21280db01ea07340f38c1d04860006004813902e207dc0d9830500022ac458081b9150d000601380330c8e00042fc86b1150a2a0c3718cb4800308c40008415031d0016002866d0cd21e32024c1650551001634f80050f19009604582ee803b04940a68036800b0f7c1ed863b0c8a00740ec849301020a7c002814d016d00762cc8424800b00740ef83df07ba041414484eb0b4a022c02c81a30c961d4400e828f07b61a7c32680490c522e0c24983c108762e0c14c806f004a0012037c07300dd039e1f183368123158c27a8091099503860ed808681bb129c13b40c5818a02ba06bc48503dd034e5ff8328805338ec73780af02ae00a2067c0090271033612780d68183233c46b847b02f102ee0bf817902d605d42ed8190816f2ea408b408187460a1202ac08102e9005602a8014815b015407040a987e20982053c2d1026102962b0837c814317dc06040038cd2000a04ec47b19361ab45bb409b848e02da04cc007173901d60f880e8805701d404c81991d06048c15d802b02e901d623c80990332073c0568e7d1d06001c1748eb9091e15fc42b807501360274080409b87d2026c48888648137026c00481128137026c15c818081371ab43ce874f07d2198c0b780a701f1026604d813f015e180c612809b015e0a4458680990522052c0528b68813302640508a7116ca0e7c62d86f1199502965868aeb02522a5a04dc09b184a31d45c182910c062d7c0128eb105761dda04dc00705d21d0a03ac2e900e9017605481ae807f14742494025814a215a002c033000a2b045678abd0cf22b2c2728870800b00940028a81151e2a445468a6515322a6c27281eb00ba0d4c434885701a60372002c1230176168c0768ce70d821b1c36c86bf000a2d1c5988a73065a2bb2002c7210246106c002803f01362d2c59984e50a0500162f380050222017453b409b8136050453a40c78012056a031c06301f102fe00480f8816f186c2e2406380c6218a052c2c9059a212204fc48508e1027643580f3013a0ae4426409d82be0b82025c38d08e9002615c809d009622ac04f800880970024025809f814a027a031c47b10d5)) (q (ReplayFast.packedGroup 6 0x4e242814b1b9100260038c2503be000c0078007184a0024008c02103e500260078013008a001c612800b000a07cc2b1823703aa01fc3d580171772021c03e4005800611e4244803d018e184c00285290012004403a817f0d020fa461b4013800e309400780150026175430f801b1a1a33d4099800b08f2031c01e80050ae200240b84005888600140bf401b8b06116c22c86410c7a08e4032870b0b5e022c6df4013802a17dc009845b08b201fc0e583ff0ca500563108451002701fc028400f800606640078025018a06fa007c003001e0c82008c00302d6123c0e28c0b0351001e0048006801b121409d4007800e003401a80e8801b001c14c800d0642077c2fb83ef090a19ac686809700960a12006c00305320782003c003000e0c84006800f80120782006c0090006014c0038199027203e415b822f02ea003c0148dd3015d001e001800d05320b0c00380090eee04e4008817102f2062c12381d30cfe1e9c3d28bcf0dfe029a008c0030eee287c0d687c70312051c0bc400d802a014c0038621033606fa003c007001a02fc004805301d1001e005800902d6071409c8179028e0624003400d819e079c00581f3037e0024124816b038a05e4682861304c61aac003c7c7031605c2000c321000e0024001800d000212ec0f4801102ea05ac700803702f2021465680d504fe2b1a008c00318a5003601b800b001205fc0b580e9001a05e2005c00300121dda003c0370642125c003800b01b205e2005c00307da18840e4800b11be05e407f803911ae227406380c1093602742f88268800f0fb4310800700a607240df400b891204ea003c003006e18841f68007001623e4074849b05723b1c4518bdb0266031a005c003006e18841f6800702160abc3bb803b1742077c0998c65018e11e442e400782fe0ae445881c9000b0abc4774003800600441904003805a000c002802302fd001600286290522180c00980370016125400f80070bd2006c451802f0596285c50d81c71419006e00380030039001e00980370016007c00286290522180c06a8413000619a40ba80e90bda00bc05d8007131a18042f24005802600dc0058003000a05fc016801f016603a2002c5e90016004c01b80271812031c0ac80050035009e0018023855e23bc00ec05300370aec05f40138012007400380e901a2006c09c82eb003a188c31485630f56058c009401b803a001c07481790582091c141862302e2002c23b8151003607ca00ec01d00463a0c0f94023837e0076005800302fe0fa4331860d0c5219a401280e900460544009860500ae05f40638191003213042ab85eb004e0aa4142817904860a0c160809b1c6208d40c4801c804f158c001817f0afe19a40308c15023e04e423c81d30489004e3148012803b007409c40238c5200946d680db057e0a0c00dc1df011604e4314802501d2036c123817d003606440c98170801719a4015803d0c4a0fb400481750392002c01980228017002401e8669005605d40bc860f0c4a0fb40e480e907ce090c001817f0cc615fc0a8837b0016048c73c85d902720afc14181d30af60ab407c805702fa031c0c884c10aae17ac0c986af02ee14cc3be81710f061c041f5803101ba18c2005c00902a200f4015817502f2183c31283ed039203a401b8283007e010400581cd03a203e42b1807b046e189433483e7049609340a782b5004e0804227845301f5002e001817f0c4a0fb40e480e9021619a40bc82d507ce090c30287790e1e1c3438886a90dfe1ab40b8827508ca060c0c48479001603dc3308c848083000c004817f007a18941f6802b02ea0724074810b0cd205e416a806306f6183c1f382430a4a1de438687110eb21ab4232846708f216dc6a18c64807f000c0bf80e9006e05442bf8669027203c42a98066807b00240b5402b84aa000c0158046802700940ef401180da0042002c195000a3b7400940398ab215542ad80c711b2010442b401d85d61eaa00dc62301ea022c00d801c804718141f68ddf095e041c21582ed049a092c19d8089004500c630786ff0eb20bf2013c563000619a411b84c7002e0c3c0438c7280170fb4312866907ce04cc10780e70015007633481db01c20322008c7651a4e00743b381490022077a00ac00901d1004630280590d3e03943b3861d0afe19a401380c70ac2004402d84890152005408c806100f2002c12f80510d6e043c0b98202804f0e440f9811700ee014422d845907ca09aa00ec027003a06540f9401d8c0a1a7c00182e700a6000400e82491ba610dc0c682a6804f000c01b83f7001202ea000c053003a0004084802703f2032a013cd27021a17fa000c01d004e000402f8d96800300e400e8001004e12ec01e85f70cda32bc01f8031026e02ba018c5810a9e00c4021403d8c5a00e6029801d0002009c25d85f700722df4179803d1a160154206878f043a1b0a01ec5810bee142c28885191a46013c04482250092103201cc01d0002009c25d80390c96015433682f3003a013401e405585e608943e3404d98a6250a01ec5810bee087404186c3009e013420640398b0217dc00e80af089201a44a1804f02d21022013c5f70d3e0fdc04c8027016a02bc200894301a60e6c20640018bee0074029866d07ba0f7c1ed80011a4e001c34f876507ee026405a83bf0776030c32a865100d2) (q (ReplayFast.packedGroup 1 0x240098c250006003c00380110009005e0038c2503bd0056003801503aa08dc0078c2503be158c2fb80170032080403d80b90a8d00560038c2503e5) (ReplayFast.packedGroup 0 0xc002800f0c52000404f800f0c5200140068000800b002c00b8015000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20300 : (runProg 6 (evenMask 217) (s20300,get4 s20300 0) p20300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h71 h74 h77 h78 h91 h96 h106 h112 h120
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u7 := (R u71 Z281 71)
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s20300 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4418,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1124 u94 94),Z6466,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u106 Z2167 106),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u71 Z316 71),(R Z5208 u91 91),(R u71 Z316 71),(R u71 Z316 71)⟩,⟨Z1398,(R (R Z7059 u74 74) u77 77),Z1398,Z1398⟩,(R u106 Z2379 106),(R Z3234 u64 64)⟩,⟨⟨(R u68 Z580 68),Z5579,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z7418,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,(R Z2689 u56 56),Z3577⟩,⟨⟨Z913,(R Z6162 u74 74),Z913,Z913⟩,(R u117 Z1905 117),(R u120 (R u117 Z2835 117) 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4670 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),Z6570,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2214,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z352 4),(R Z5325 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1495 u94 94),(R Z7177 u77 77),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2420,(R u120 Z3301 120)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R Z5789 u48 48) u112 112),(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨Z1744,Z7486,Z1744,Z1744⟩,(R u53 Z2722 53),Z3645⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z6242 u77 77),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z1966,(R u120 Z2903 120),Z3881⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5036 u48 48) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1229 u96 96),Z6646,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2240,Z3088⟩,⟨⟨(R u65 Z427 65),Z5417,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1554 32),Z7229,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3412⟩,⟨⟨(R u71 Z740 71),(R (R Z5850 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1813 u67 67),(R Z7611 u64 64),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u117 Z2743 117),Z3726⟩,⟨⟨(R u68 Z1008 68),Z6322,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u71 Z2010 71),(R u57 Z2927 57),Z4170⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5114,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z6712 u64 64),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,Z2299,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z5496 u91 91),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1571,(R Z7303 u77 77),Z1571,Z1571⟩,Z2611,Z3488⟩,⟨⟨(R u65 Z849 65),Z6018,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),Z7713,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 (R u117 Z2782 117) 120),Z3780⟩,⟨⟨(R u117 Z1065 117),Z6394,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u120 Z2068 120),(R u121 Z2943 121),Z4302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4526 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1128 u94 94),(R Z6490 u64 64),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u106 (R Z2184 u74 74) 106),(R u57 Z3000 57)⟩,⟨⟨(R u71 Z323 71),Z5233,(R u71 Z323 71),(R u71 Z323 71)⟩,⟨Z1418,(R Z7079 u74 74),Z1418,Z1418⟩,(R u106 (R u78 Z2392 78) 106),Z3243⟩,⟨⟨(R u68 Z592 68),(R (R Z5687 u48 48) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1659,Z7435,Z1659,Z1659⟩,Z2694,Z3586⟩,⟨⟨Z917,Z6174,Z917,Z917⟩,(R u117 Z1913 117),(R u117 Z2845 117),Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4706,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u71 Z1175 71),Z6594,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2220,Z3052⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z5339,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1499 u77 77),(R (R Z7187 u64 64) u77 77),(R Z1499 u77 77),(R Z1499 u77 77)⟩,Z2441,Z3333⟩,⟨⟨Z709,(R (R Z5801 u48 48) u112 112),Z709,Z709⟩,⟨Z1761,(R Z7500 u64 64),Z1761,Z1761⟩,(R u53 Z2728 53),Z3683⟩,⟨⟨(R u4 Z978 4),(R Z6262 u77 77),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1971,(R u120 Z2907 120),Z3885⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5072,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1268 121),Z6658,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2266 u42 42),Z3095⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z5424 u48 48) u91 91) u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1558 32),(R Z7247 u64 64),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3418⟩,⟨⟨Z750,Z5868,Z750,Z750⟩,⟨(R Z1817 u67 67),Z7657,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u117 Z2748 117),Z3732⟩,⟨⟨(R u68 Z1015 68),Z6342,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u71 Z2021 71),(R u121 Z2931 121),Z4198⟩⟩,⟨⟨⟨(R Z249 u14 14),Z5160,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R Z1339 u74 74) u94 94),Z6790,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,Z2322,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R (R Z5535 u48 48) u112 112),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨Z1595,(R Z7344 u77 77),Z1595,Z1595⟩,Z2635,Z3496⟩,⟨⟨Z882,(R Z6102 u74 74),Z882,Z882⟩,⟨(R u68 Z1857 68),(R Z7731 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2786 117),Z3797⟩,⟨⟨(R u30 Z1087 30),Z6406,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u57 Z2095 57),(R u57 Z2947 57),(R (R (R Z4342 u48 48) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4622 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u7 7),Z6506,(R Z1153 u7 7),(R Z1153 u7 7)⟩,(R u106 (R Z2188 u74 74) 106),(R u57 Z3010 57)⟩,⟨⟨(R u71 (R Z330 u67 67) 71),(R (R Z5278 u48 48) u112 112),(R u71 (R Z330 u67 67) 71),(R u71 (R Z330 u67 67) 71)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z7109 u74 74),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,Z2412,Z3256⟩,⟨⟨(R Z620 u14 14),(R (R Z5718 u48 48) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1698 65),(R Z7460 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2703 120),Z3595⟩,⟨⟨Z941,Z6206,Z941,Z941⟩,Z1924,(R u120 Z2893 120),Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4945 u48 48) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1190 32),Z6610,(R u32 Z1190 32),(R u32 Z1190 32)⟩,Z2224,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z373 68),(R (R Z5390 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u30 Z1505 30),Z7197,(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2445,Z3351⟩,⟨⟨Z717,(R (R Z5822 u48 48) u112 112),Z717,Z717⟩,⟨Z1782,Z7532,Z1782,Z1782⟩,(R u53 Z2735 53),Z3696⟩,⟨⟨(R u4 Z986 4),(R Z6282 u77 77),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1977,(R u120 Z2911 120),Z4102⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5086,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1280 121),(R Z6672 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u106 Z2271 106),Z3099⟩,⟨⟨Z493,(R (R (R Z5457 u48 48) u91 91) u112 112),Z493,Z493⟩,⟨(R u32 Z1562 32),(R Z7264 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2581,Z3425⟩,⟨⟨(R u32 Z766 32),Z5970,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u4 Z1827 4),(R Z7672 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2752 117),Z3738⟩,⟨⟨(R u53 Z1032 53),Z6354,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R Z2051 u48 48) u56 56),(R u121 Z2935 121),Z4246⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z5173 u48 48) u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1349,(R Z6838 u64 64),Z1349,Z1349⟩,(R Z2344 u77 77),(R u30 Z3177 30)⟩,⟨⟨(R u4 Z554 4),(R (R Z5566 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7368 u77 77),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,Z2661,Z3505⟩,⟨⟨Z890,(R Z6118 u74 74),Z890,Z890⟩,⟨(R u68 Z1863 68),(R Z7841 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2817 53),Z3805⟩,⟨⟨Z1103,Z6422,Z1103,Z1103⟩,(R u121 (R u106 Z2117 106) 121),(R u57 Z2953 57),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4654 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1160,Z6526,Z1160,Z1160⟩,Z2198,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z345 4),(R (R Z5297 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1447,(R Z7138 u74 74),Z1447,Z1447⟩,Z2416,Z3261⟩,⟨⟨(R u78 (R (R Z700 u74 74) u77 77) 78),Z5730,(R u78 (R (R Z700 u74 74) u77 77) 78),(R u78 (R (R Z700 u74 74) u77 77) 78)⟩,⟨Z1712,Z7476,Z1712,Z1712⟩,(R u120 Z2709 120),Z3633⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6226,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z1959,(R u120 Z2899 120),Z3876⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4977,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u120 Z1215 120),(R Z6628 u64 64),(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2236,Z3084⟩,⟨⟨Z387,(R (R Z5401 u48 48) u112 112),Z387,Z387⟩,⟨(R u32 (R u30 Z1513 30) 32),Z7206,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,(R Z2449 u112 112),Z3359⟩,⟨⟨(R u71 Z736 71),(R (R Z5841 u48 48) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1799,Z7580,Z1799,Z1799⟩,(R u117 Z2739 117),Z3721⟩,⟨⟨(R u68 Z999 68),Z6302,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2004,(R u57 Z2918 57),Z4134⟩⟩,⟨⟨⟨(R u68 (R Z174 u67 67) 68),(R Z5100 u91 91),(R u68 (R Z174 u67 67) 68),(R u68 (R Z174 u67 67) 68)⟩,⟨(R u30 Z1300 30),(R Z6700 u64 64),(R u30 Z1300 30),(R u30 Z1300 30)⟩,(R u106 Z2282 106),Z3103⟩,⟨⟨Z515,(R (R (R Z5488 u48 48) u91 91) u112 112),Z515,Z515⟩,⟨Z1567,Z7290,Z1567,Z1567⟩,Z2607,Z3441⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5986,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1834 4),(R Z7686 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2761 53),Z3749⟩,⟨⟨(R u117 Z1058 117),Z6374,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z2056 u48 48) u56 56),(R u121 Z2939 121),Z4266⟩⟩,⟨⟨⟨(R u78 Z269 78),Z5181,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1366,Z6871,Z1366,Z1366⟩,Z2348,(R Z3209 u94 94)⟩,⟨⟨(R u4 Z561 4),(R (R Z5571 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z7399,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,Z2666,Z3566⟩,⟨⟨Z899,(R Z6142 u74 74),Z899,Z899⟩,(R u53 Z1879 53),(R u53 Z2821 53),Z3833⟩,⟨⟨Z1115,Z6442,Z1115,Z1115⟩,(R u121 Z2125 121),(R u121 Z2976 121),(R (R Z4395 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4486 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1125,Z6470,Z1125,Z1125⟩,(R u106 Z2173 106),(R u121 Z2981 121)⟩,⟨⟨(R u71 Z317 71),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u71 Z317 71),(R u71 Z317 71)⟩,⟨(R u32 Z1401 32),(R Z7068 u74 74),(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u106 Z2380 106),(R Z3235 u64 64)⟩,⟨⟨(R u68 Z581 68),Z5586,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z7420,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,(R Z2691 u56 56),Z3579⟩,⟨⟨Z914,(R (R Z6166 u64 64) u74 74),Z914,Z914⟩,(R u117 Z1907 117),(R u120 (R u117 Z2836 117) 120),Z3858⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4686,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1169 71),Z6578,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2215,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z5333 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z7179 u77 77),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,Z2438,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z705,Z5794,Z705,Z705⟩,⟨(R u106 Z1746 106),(R Z7487 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u53 Z2724 53),Z3649⟩,⟨⟨Z970,(R Z6246 u77 77),Z970,Z970⟩,Z1968,(R u120 Z2904 120),Z3882⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5040 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1235,(R Z6650 u64 64),Z1235,Z1235⟩,Z2241,Z3090⟩,⟨⟨(R u65 Z428 65),(R Z5419 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1555 32),(R Z7237 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3413⟩,⟨⟨Z741,(R (R Z5851 u48 48) u112 112),Z741,Z741⟩,⟨(R Z1814 u67 67),Z7640,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u117 Z2744 117),Z3727⟩,⟨⟨(R u68 Z1010 68),Z6326,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u71 Z2012 71),(R u57 Z2928 57),Z4182⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5131 u48 48) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1336 u94 94),(R Z6734 u74 74),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2316,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z541 u67 67),(R Z5500 u91 91),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1572,(R Z7304 u77 77),Z1572,Z1572⟩,Z2613,Z3489⟩,⟨⟨(R u65 Z851 65),Z6022,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),(R Z7717 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 (R u117 Z2783 117) 120),Z3784⟩,⟨⟨(R u117 Z1067 117),(R Z6398 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u120 Z2072 120),(R u121 Z2944 121),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4534,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1129,(R Z6492 u64 64),Z1129,Z1129⟩,(R u106 (R Z2185 u74 74) 106),(R u57 Z3001 57)⟩,⟨⟨(R u71 Z327 71),Z5259,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1435,(R Z7083 u74 74),Z1435,Z1435⟩,(R u106 (R u78 Z2393 78) 106),Z3244⟩,⟨⟨Z615,(R (R Z5688 u48 48) u112 112),Z615,Z615⟩,⟨(R u1 Z1663 1),Z7441,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2697 120),Z3591⟩,⟨⟨Z935,Z6186,Z935,Z935⟩,(R u117 Z1914 117),(R u117 Z2846 117),Z3862⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4722,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1177,(R Z6600 u64 64),Z1177,Z1177⟩,Z2221,Z3068⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5356 u48 48) u112 112),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z7191,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,Z2442,Z3335⟩,⟨⟨Z711,Z5816,Z711,Z711⟩,⟨Z1765,Z7501,Z1765,Z1765⟩,(R u53 Z2729 53),Z3684⟩,⟨⟨(R u4 Z980 4),(R Z6266 u77 77),(R u4 Z980 4),(R u4 Z980 4)⟩,Z1973,(R u120 Z2908 120),Z3886⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5074,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1270 121),Z6662,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2267 u48 48),Z3096⟩,⟨⟨(R Z464 u42 42),(R Z5425 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1559 32),Z7258,(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3420⟩,⟨⟨(R u71 Z751 71),Z5872,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z7658,Z1818,Z1818⟩,(R u117 Z2749 117),Z3733⟩,⟨⟨(R u68 Z1016 68),(R Z6346 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u71 Z2023 71),(R u121 Z2932 121),Z4206⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z5165 u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1340 u74 74) u94 94),Z6803,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,Z2323,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z546,(R (R Z5552 u48 48) u112 112),Z546,Z546⟩,⟨Z1599,(R (R Z7352 u64 64) u77 77),Z1599,Z1599⟩,Z2639,Z3498⟩,⟨⟨Z885,(R (R Z6106 u74 74) u77 77),Z885,Z885⟩,⟨(R u68 Z1859 68),Z7791,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2787 117),Z3800⟩,⟨⟨Z1088,Z6414,Z1088,Z1088⟩,(R u57 Z2102 57),(R u57 Z2948 57),(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4649 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1155 u7 7),Z6510,(R Z1155 u7 7),(R Z1155 u7 7)⟩,Z2189,(R u57 Z3011 57)⟩,⟨⟨(R u71 (R Z332 u67 67) 71),Z5283,(R u71 (R Z332 u67 67) 71),(R u71 (R Z332 u67 67) 71)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z7116 u74 74),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,Z2413,Z3258⟩,⟨⟨(R Z621 u14 14),Z5719,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1700 65),Z7465,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2704 120),Z3596⟩,⟨⟨Z942,Z6214,Z942,Z942⟩,Z1937,(R u120 Z2894 120),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4950,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1196 32),Z6618,(R u32 Z1196 32),(R u32 Z1196 32)⟩,Z2225,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z377 68),(R (R Z5397 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u30 Z1507 30),Z7198,(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2446,Z3352⟩,⟨⟨Z718,Z5823,Z718,Z718⟩,⟨Z1787,Z7569,Z1787,Z1787⟩,(R u53 Z2736 53),Z3716⟩,⟨⟨(R u4 Z987 4),(R Z6286 u77 77),(R u4 Z987 4),(R u4 Z987 4)⟩,Z1982,(R u57 Z2914 57),Z4122⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5087,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1282 u91 91),Z6678,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u106 Z2272 106),Z3100⟩,⟨⟨Z503,(R (R (R Z5474 u48 48) u91 91) u112 112),Z503,Z503⟩,⟨(R u32 Z1563 32),Z7269,(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2582,Z3427⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5974,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u4 Z1828 4),Z7675,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2753,Z3739⟩,⟨⟨(R u53 Z1038 53),Z6358,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2052 u48 48),(R u121 Z2936 121),Z4250⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z5175 u48 48) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1358,Z6849,Z1358,Z1358⟩,(R Z2345 u77 77),(R Z3179 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z5567 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7392 u77 77),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2662,Z3506⟩,⟨⟨Z892,(R Z6122 u74 74),Z892,Z892⟩,⟨(R u68 Z1864 68),(R Z7850 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2818 53),Z3806⟩,⟨⟨Z1105,Z6426,Z1105,Z1105⟩,(R u121 (R u106 Z2119 106) 121),(R u57 Z2955 57),Z4390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4662 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1161 71),(R Z6529 u64 64),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2207,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z346 4),Z5312,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u30 Z1450 30),(R Z7143 u74 74),(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2417,Z3263⟩,⟨⟨(R (R u78 (R (R Z701 u74 74) u77 77) 78) u94 94),(R (R Z5736 u48 48) u112 112),(R (R u78 (R (R Z701 u74 74) u77 77) 78) u94 94),(R (R u78 (R (R Z701 u74 74) u77 77) 78) u94 94)⟩,⟨(R Z1734 u42 42),Z7480,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u120 Z2710 120),Z3641⟩,⟨⟨(R Z966 u67 67),(R Z6232 u64 64),(R Z966 u67 67),(R Z966 u67 67)⟩,Z1961,(R u120 Z2900 120),Z3877⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5007,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u120 Z1218 120),Z6630,(R u120 Z1218 120),(R u120 Z1218 120)⟩,Z2237,Z3085⟩,⟨⟨(R u1 Z389 1),(R (R Z5402 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z7212,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,(R Z2450 u112 112),Z3373⟩,⟨⟨Z737,(R (R Z5842 u48 48) u112 112),Z737,Z737⟩,⟨Z1802,Z7586,Z1802,Z1802⟩,(R u117 Z2740 117),Z3722⟩,⟨⟨(R u68 Z1002 68),Z6306,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2005,(R u57 Z2920 57),Z4142⟩⟩,⟨⟨⟨Z175,(R (R Z5108 u48 48) u112 112),Z175,Z175⟩,⟨Z1302,Z6702,Z1302,Z1302⟩,(R u106 Z2284 106),Z3104⟩,⟨⟨Z517,(R (R (R Z5489 u48 48) u91 91) u112 112),Z517,Z517⟩,⟨Z1568,(R Z7291 u64 64),Z1568,Z1568⟩,Z2608,Z3470⟩,⟨⟨(R u1 Z814 1),Z5998,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),(R Z7687 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2762 53),Z3756⟩,⟨⟨(R u117 Z1059 117),Z6378,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u120 Z2059 120),(R u121 Z2940 121),(R (R Z4286 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u78 Z274 78),Z5190,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1367,(R Z7038 u74 74),Z1367,Z1367⟩,Z2356,Z3211⟩,⟨⟨(R u4 Z563 4),Z5572,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1611 32),Z7406,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2668,Z3572⟩,⟨⟨Z901,(R Z6146 u74 74),Z901,Z901⟩,(R u53 Z1885 53),(R u53 Z2822 53),Z3835⟩,⟨⟨Z1118,(R Z6446 u64 64),Z1118,Z1118⟩,(R u121 Z2126 121),(R u121 Z2977 121),Z4398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4490,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1126 u94 94),Z6482,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u106 Z2179 106),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u71 Z321 71),(R Z5217 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1404,(R Z7069 u74 74),Z1404,Z1404⟩,(R u106 (R u78 Z2381 78) 106),Z3237⟩,⟨⟨(R u68 Z589 68),(R (R Z5673 u48 48) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z7431,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,(R Z2692 u56 56),Z3581⟩,⟨⟨Z915,(R (R Z6168 u64 64) u74 74),Z915,Z915⟩,(R u117 Z1909 117),(R u117 Z2843 117),Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4690,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u71 Z1172 71),Z6590,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2216,(R u121 Z3037 121)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z5334,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1497 u77 77) u94 94),(R Z7184 u77 77),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,Z2439,Z3319⟩,⟨⟨Z706,(R (R Z5797 u48 48) u112 112),Z706,Z706⟩,⟨(R u106 Z1752 106),Z7490,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u53 Z2725 53),Z3651⟩,⟨⟨(R u4 Z973 4),(R Z6250 u77 77),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1969,(R u120 Z2905 120),Z3883⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5041 u48 48) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1239 57),(R Z6652 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2242,Z3091⟩,⟨⟨(R (R Z436 u74 74) u77 77),(R Z5420 u91 91),(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,⟨(R u32 Z1556 32),Z7239,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3415⟩,⟨⟨(R u71 Z748 71),(R (R Z5852 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1815 u67 67),(R Z7642 u64 64),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u117 Z2745 117),Z3729⟩,⟨⟨(R u68 Z1012 68),Z6330,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u71 Z2013 71),(R u57 Z2929 57),Z4190⟩⟩,⟨⟨⟨(R u71 (R u65 Z213 65) 71),(R (R Z5141 u48 48) u112 112),(R u71 (R u65 Z213 65) 71),(R u71 (R u65 Z213 65) 71)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z6739 u74 74),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,Z2319,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R Z5508 u91 91),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨Z1593,(R (R Z7306 u64 64) u77 77),Z1593,Z1593⟩,Z2623,Z3493⟩,⟨⟨Z859,(R Z6026 u64 64),Z859,Z859⟩,⟨(R u68 Z1853 68),(R Z7722 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2784 117),Z3789⟩,⟨⟨(R u117 Z1069 117),(R Z6400 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2078 u112 112),(R u121 Z2945 121),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4594 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,Z6497,Z1134,Z1134⟩,(R u106 (R Z2186 u74 74) 106),(R u57 Z3002 57)⟩,⟨⟨(R u71 (R Z328 u67 67) 71),(R (R Z5261 u48 48) u112 112),(R u71 (R Z328 u67 67) 71),(R u71 (R Z328 u67 67) 71)⟩,⟨Z1436,(R Z7086 u74 74),Z1436,Z1436⟩,(R u78 Z2394 78),Z3247⟩,⟨⟨Z618,(R (R Z5691 u48 48) u112 112),Z618,Z618⟩,⟨(R u65 Z1689 65),(R Z7443 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 Z2698 120),Z3593⟩,⟨⟨Z938,Z6189,Z938,Z938⟩,(R u117 Z1917 117),(R u117 Z2847 117),Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4914 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1182,Z6602,Z1182,Z1182⟩,Z2222,Z3072⟩,⟨⟨(R u68 Z371 68),(R (R Z5366 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z7193,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,Z2443,Z3337⟩,⟨⟨Z712,(R (R Z5817 u48 48) u112 112),Z712,Z712⟩,⟨Z1770,Z7509,Z1770,Z1770⟩,(R u53 Z2731 53),Z3691⟩,⟨⟨(R u4 Z982 4),(R Z6270 u77 77),(R u4 Z982 4),(R u4 Z982 4)⟩,Z1974,(R u120 Z2909 120),Z4066⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5081 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1271 121),Z6664,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2268 u42 42) u48 48),Z3097⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z5429 u91 91),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u32 Z1560 32),Z7262,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2560,Z3422⟩,⟨⟨(R Z754 u77 77),(R Z5958 u74 74),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u4 Z1822 4),(R Z7659 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2750 117),Z3735⟩,⟨⟨Z1023,(R Z6348 u64 64),Z1023,Z1023⟩,Z2024,(R u121 Z2933 121),Z4210⟩⟩,⟨⟨⟨Z251,Z5170,Z251,Z251⟩,⟨Z1346,Z6826,Z1346,Z1346⟩,Z2332,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z548 4),Z5556,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7363 u77 77),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2658,Z3500⟩,⟨⟨Z887,(R Z6110 u74 74),Z887,Z887⟩,⟨(R u68 Z1860 68),(R Z7793 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2788 117),Z3801⟩,⟨⟨(R u30 Z1090 30),Z6416,(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R u121 (R u106 Z2112 106) 121),(R u57 Z2950 57),(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4650 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1156,Z6514,Z1156,Z1156⟩,Z2194,(R u57 Z3012 57)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5285 u48 48) u112 112),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z7117 u64 64) u74 74),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,Z2414,Z3259⟩,⟨⟨(R u78 Z693 78),Z5723,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1703 65),Z7471,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 Z2705 120),Z3613⟩,⟨⟨Z950,Z6222,Z950,Z950⟩,Z1954,(R u120 Z2895 120),Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1205 u56 56),Z6622,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2233,(R Z3077 u64 64)⟩,⟨⟨(R u68 Z378 68),(R (R Z5398 u48 48) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u30 Z1509 30),Z7199,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2447,Z3353⟩,⟨⟨Z721,Z5837,Z721,Z721⟩,⟨Z1788,Z7573,Z1788,Z1788⟩,(R u117 Z2737 117),Z3718⟩,⟨⟨(R u4 Z989 4),Z6294,(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z1999 u7 7),(R u57 Z2916 57),Z4126⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5088 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1288,Z6682,Z1288,Z1288⟩,Z2276,Z3101⟩,⟨⟨Z512,(R Z5476 u91 91),Z512,Z512⟩,⟨Z1565,(R Z7277 u64 64),Z1565,Z1565⟩,Z2585,Z3428⟩,⟨⟨(R u78 Z785 78),Z5978,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1831 4),(R Z7677 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2758 53),Z3741⟩,⟨⟨(R u117 Z1053 117),Z6366,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R Z2054 u48 48) u56 56),(R u121 Z2937 121),(R Z4254 u91 91)⟩⟩,⟨⟨⟨Z264,(R (R Z5176 u48 48) u112 112),Z264,Z264⟩,⟨Z1363,Z6853,Z1363,Z1363⟩,(R Z2346 u77 77),Z3205⟩,⟨⟨(R u4 Z557 4),(R (R Z5569 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z7396 u64 64) u77 77),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,Z2663,Z3540⟩,⟨⟨Z895,(R Z6126 u74 74),Z895,Z895⟩,Z1865,(R u53 Z2819 53),Z3823⟩,⟨⟨Z1108,Z6430,Z1108,Z1108⟩,(R u121 Z2121 121),(R u121 Z2974 121),(R (R Z4393 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4665 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1163 71),(R Z6530 u64 64),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2210,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1473,(R (R Z7144 u64 64) u74 74),Z1473,Z1473⟩,Z2418,(R u120 Z3292 120)⟩,⟨⟨(R (R u78 (R Z702 u77 77) 78) u94 94),(R (R Z5737 u48 48) u112 112),(R (R u78 (R Z702 u77 77) 78) u94 94),(R (R u78 (R Z702 u77 77) 78) u94 94)⟩,⟨(R Z1738 u42 42),Z7483,(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2716,Z3642⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R Z6234 u77 77),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z1963,(R u120 Z2901 120),Z3878⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5022 u48 48) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u120 Z1221 120),Z6634,(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z2238,Z3086⟩,⟨⟨(R u1 Z392 1),Z5406,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1518 30),Z7218,(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R Z2452 u112 112),Z3375⟩,⟨⟨Z738,(R (R Z5845 u48 48) u112 112),Z738,Z738⟩,⟨Z1803,(R Z7587 u64 64),Z1803,Z1803⟩,(R u117 Z2741 117),Z3724⟩,⟨⟨(R u68 Z1004 68),Z6314,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u71 Z2007 71),(R u57 Z2921 57),(R (R Z4162 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5109,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u30 Z1305 30),(R Z6708 u64 64),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R Z2293 u112 112),Z3105⟩,⟨⟨Z518,(R (R (R Z5492 u48 48) u91 91) u112 112),Z518,Z518⟩,⟨Z1569,(R Z7296 u77 77),Z1569,Z1569⟩,Z2609,Z3471⟩,⟨⟨(R u65 Z840 65),Z6002,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),Z7702,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 (R u117 Z2780 117) 120),Z3763⟩,⟨⟨(R u117 Z1062 117),Z6382,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u120 Z2062 120),(R u121 Z2941 121),Z4290⟩⟩,⟨⟨⟨Z277,Z5192,Z277,Z277⟩,⟨Z1394,(R Z7041 u74 74),Z1394,Z1394⟩,(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z3232 u64 64)⟩,⟨⟨(R u4 Z564 4),Z5575,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1612 32),Z7408,(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2674,Z3574⟩,⟨⟨Z908,(R Z6150 u74 74),Z908,Z908⟩,(R u117 Z1900 117),(R u120 (R u117 Z2833 117) 120),Z3837⟩,⟨⟨Z1121,Z6450,Z1121,Z1121⟩,(R u121 Z2128 121),(R u121 (R u106 Z2978 106) 121),Z4402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4493,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1127 u94 94),Z6486,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u106 Z2183 106),Z2999⟩,⟨⟨(R u71 Z322 71),(R (R Z5228 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u32 Z1407 32),(R Z7077 u74 74),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u106 Z2391 106),Z3242⟩,⟨⟨(R u68 Z590 68),(R (R Z5680 u48 48) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1623 32),(R Z7433 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u120 Z2693 120),Z3585⟩,⟨⟨Z916,(R Z6170 u77 77),Z916,Z916⟩,(R u117 Z1911 117),(R u117 Z2844 117),Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4702,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u71 Z1174 71),Z6592,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2217,(R u121 Z3039 121)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z5338,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z7185 u77 77),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,Z2440,Z3331⟩,⟨⟨Z708,(R (R Z5800 u48 48) u112 112),Z708,Z708⟩,⟨(R u106 Z1755 106),Z7499,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2726 53),Z3682⟩,⟨⟨(R u4 Z976 4),(R Z6258 u77 77),(R u4 Z976 4),(R u4 Z976 4)⟩,Z1970,(R u120 Z2906 120),Z3884⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5042,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1248 57),Z6654,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2264 u42 42) u48 48),Z3093⟩,⟨⟨(R Z461 u14 14),(R Z5422 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1557 32),Z7245,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3417⟩,⟨⟨(R u71 Z749 71),Z5862,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1816 u67 67),Z7653,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u117 Z2747 117),Z3730⟩,⟨⟨(R u68 Z1013 68),Z6340,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u71 Z2018 71),(R u121 Z2930 121),(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z214 65) 71),(R (R Z5158 u48 48) u112 112),(R u71 (R u65 Z214 65) 71),(R u71 (R u65 Z214 65) 71)⟩,⟨(R Z1338 u74 74),Z6755,(R Z1338 u74 74),(R Z1338 u74 74)⟩,Z2321,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R (R Z5525 u48 48) u112 112),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨Z1594,(R (R Z7342 u64 64) u77 77),Z1594,Z1594⟩,Z2634,Z3495⟩,⟨⟨Z864,(R Z6028 u64 64),Z864,Z864⟩,⟨(R u68 Z1854 68),(R Z7729 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2785 117),Z3792⟩,⟨⟨Z1076,Z6402,Z1076,Z1076⟩,Z2083,Z2946,(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4602,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1151,Z6502,Z1151,Z1151⟩,(R u106 (R Z2187 u74 74) 106),(R u57 Z3003 57)⟩,⟨⟨(R u71 (R Z329 u67 67) 71),Z5266,(R u71 (R Z329 u67 67) 71),(R u71 (R Z329 u67 67) 71)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z7098 u74 74),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2401,Z3255⟩,⟨⟨Z619,(R (R Z5692 u48 48) u112 112),Z619,Z619⟩,⟨(R u65 Z1692 65),Z7458,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 Z2699 120),Z3594⟩,⟨⟨Z940,Z6202,Z940,Z940⟩,Z1919,(R u120 Z2891 120),Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4938,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1184 32),Z6606,(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2223,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z372 68),(R (R Z5383 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z7195,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,Z2444,Z3341⟩,⟨⟨Z715,(R (R Z5821 u48 48) u112 112),Z715,Z715⟩,⟨Z1773,(R Z7511 u64 64),Z1773,Z1773⟩,(R u53 Z2732 53),Z3694⟩,⟨⟨(R u4 Z984 4),(R Z6274 u77 77),(R u4 Z984 4),(R u4 Z984 4)⟩,Z1975,(R u120 Z2910 120),(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5082,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1279 121),Z6666,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u106 Z2270 106),Z3098⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z5447 u48 48) u91 91) u112 112),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1561 32),Z7263,(R u32 Z1561 32),(R u32 Z1561 32)⟩,Z2576,Z3424⟩,⟨⟨Z758,Z5962,Z758,Z758⟩,⟨(R u4 Z1825 4),(R Z7666 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2751 117),Z3737⟩,⟨⟨(R u53 Z1027 53),Z6350,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2034,(R u121 Z2934 121),(R (R Z4226 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z5172 u48 48) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1347,(R Z6828 u64 64),Z1347,Z1347⟩,Z2342,Z3158⟩,⟨⟨(R u4 Z551 4),(R (R Z5559 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7367 u77 77),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2660,Z3503⟩,⟨⟨Z888,(R Z6114 u74 74),Z888,Z888⟩,⟨(R u68 Z1862 68),(R Z7795 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2789 117),Z3803⟩,⟨⟨(R u30 Z1093 30),Z6418,(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R u121 (R u106 Z2115 106) 121),(R u57 Z2951 57),(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4653 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1158 71),Z6521,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2196,(R u57 Z3013 57)⟩,⟨⟨Z334,(R (R Z5296 u48 48) u112 112),Z334,Z334⟩,⟨(R Z1446 u96 96),(R (R Z7127 u64 64) u74 74),(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2415,Z3260⟩,⟨⟨(R (R u78 (R (R Z699 u74 74) u77 77) 78) u94 94),(R (R Z5725 u48 48) u112 112),(R (R u78 (R (R Z699 u74 74) u77 77) 78) u94 94),(R (R u78 (R (R Z699 u74 74) u77 77) 78) u94 94)⟩,⟨Z1706,Z7472,Z1706,Z1706⟩,Z2706,Z3620⟩,⟨⟨Z956,Z6224,Z956,Z956⟩,Z1957,(R u120 Z2897 120),Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4972 u48 48) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u120 Z1212 120),(R Z6626 u64 64),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2234,(R Z3078 u64 64)⟩,⟨⟨(R u68 Z379 68),(R (R Z5400 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z7201 u64 64),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,(R Z2448 u112 112),Z3355⟩,⟨⟨Z724,(R (R Z5838 u48 48) u112 112),Z724,Z724⟩,⟨Z1789,(R Z7577 u64 64),Z1789,Z1789⟩,(R u117 Z2738 117),Z3719⟩,⟨⟨(R u4 Z990 4),Z6298,(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2003 u7 7),(R u57 Z2917 57),(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u30 Z1299 30),(R Z6688 u64 64),(R u30 Z1299 30),(R u30 Z1299 30)⟩,Z2278,Z3102⟩,⟨⟨Z514,(R (R (R Z5481 u48 48) u91 91) u112 112),Z514,Z514⟩,⟨Z1566,Z7287,Z1566,Z1566⟩,Z2602,Z3430⟩,⟨⟨(R u78 Z786 78),Z5982,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1833 4),(R Z7681 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2759 53),Z3745⟩,⟨⟨(R u117 Z1056 117),Z6370,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R Z2055 u48 48) u56 56),(R u121 Z2938 121),Z4258⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R Z5177 u48 48) u112 112),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1364,Z6854,Z1364,Z1364⟩,(R Z2347 u77 77),(R Z3206 u94 94)⟩,⟨⟨(R u4 Z560 4),(R (R Z5570 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z7398,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,Z2665,Z3546⟩,⟨⟨Z897,(R Z6138 u74 74),Z897,Z897⟩,(R u53 Z1874 53),(R u53 Z2820 53),Z3830⟩,⟨⟨Z1114,Z6438,Z1114,Z1114⟩,(R u121 Z2123 121),(R u121 (R u106 Z2975 106) 121),(R (R Z4394 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4666 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1165 71),(R Z6532 u64 64),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2212,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z351 4),(R Z5324 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1484,(R Z7173 u77 77),Z1484,Z1484⟩,Z2419,(R u120 Z3295 120)⟩,⟨⟨(R (R u78 (R (R Z703 u74 74) u77 77) 78) u94 94),Z5752,(R (R u78 (R (R Z703 u74 74) u77 77) 78) u94 94),(R (R u78 (R (R Z703 u74 74) u77 77) 78) u94 94)⟩,⟨(R u106 Z1743 106),(R Z7485 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2721 53),Z3644⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R Z6238 u77 77),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z1965,(R u120 Z2902 120),Z3880⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5029 u48 48) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u120 Z1224 120),Z6642,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2239,Z3087⟩,⟨⟨(R u1 Z398 1),Z5410,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z7220,Z1553,Z1553⟩,Z2453,Z3376⟩,⟨⟨(R u71 Z739 71),(R (R Z5846 u48 48) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1808,(R Z7604 u64 64),Z1808,Z1808⟩,(R u117 Z2742 117),Z3725⟩,⟨⟨(R u68 Z1006 68),Z6318,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2008,(R u57 Z2926 57),Z4166⟩⟩,⟨⟨⟨(R u71 (R u65 Z202 65) 71),Z5113,(R u71 (R u65 Z202 65) 71),(R u71 (R u65 Z202 65) 71)⟩,⟨Z1312,(R Z6710 u64 64),Z1312,Z1312⟩,Z2295,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z532,(R (R (R Z5493 u48 48) u91 91) u112 112),Z532,Z532⟩,⟨Z1570,(R Z7298 u77 77),Z1570,Z1570⟩,Z2610,Z3472⟩,⟨⟨(R u65 Z843 65),Z6006,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),(R Z7704 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 (R u117 Z2781 117) 120),Z3778⟩,⟨⟨(R u117 Z1064 117),Z6390,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u120 Z2066 120),(R u121 Z2942 121),Z4294⟩⟩,⟨⟨⟨(R u71 Z315 71),(R (R Z5201 u48 48) u112 112),(R u71 Z315 71),(R u71 Z315 71)⟩,⟨(R u32 Z1395 32),(R Z7048 u74 74),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z3233 u64 64)⟩,⟨⟨(R u68 Z577 68),Z5576,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1614 32),Z7411,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2680,Z3575⟩,⟨⟨Z911,(R Z6158 u74 74),Z911,Z911⟩,(R u117 Z1903 117),(R u120 (R u117 Z2834 117) 120),Z3839⟩,⟨⟨(R Z1123 u94 94),Z6462,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u106 Z2164 106),(R u121 Z2979 121),Z4414⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20300 ok20300)
