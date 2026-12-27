import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s19923 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9150503897146556252218) (lf 155655) (lf 155655)) (node (lf 134702322458773) (lf 118756651761676) (lf 134702322458773) (lf 134702322458773)) (lf 15101305037) (lf 3260709)) (node (node (lf 1140973581) (lf 131948912214094) (lf 1140973581) (lf 1140973581)) (node (lf 4765294659) (lf 8117261028144852451348) (lf 4765294659) (lf 4765294659)) (lf 1908841) (lf 3252619)) (node (node (lf 483355) (lf 9150666050922397696102) (lf 483355) (lf 483355)) (node (lf 51132458639373) (lf 120956346138646) (lf 51132458639373) (lf 51132458639373)) (lf 1974511) (lf 963882479503720524)) (node (node (lf 12148056227) (lf 1022425978204897318) (lf 12148056227) (lf 12148056227)) (node (lf 51133264076821) (lf 103366441533496) (lf 51133264076821) (lf 51133264076821)) (lf 16577781975) (lf 8855401024664405458996))) (node (node (node (lf 106501) (lf 8265105217603160948794) (lf 106501) (lf 106501)) (node (lf 94300641405253634983526424) (lf 82472901722126) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 53332287299617) (lf 3506491)) (node (node (lf 936836693155233932) (lf 1144040757645852750) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8412634141899923931268) (lf 8117414150532183326740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136904835915945) (lf 3408255)) (node (node (lf 4093911061) (lf 124804099604494) (lf 4093911061) (lf 4093911061)) (node (lf 8117504253868195217548) (lf 8117423161029972967450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 958547) (lf 126452897726548)) (node (node (lf 3825606697) (lf 1022435876628267088) (lf 3825606697) (lf 3825606697)) (node (lf 103367511432038389123694614) (lf 936853182406590526) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1121531563521933496) (lf 1008908577555300406))) (node (node (node (lf 204807) (lf 9371981919621785370682) (lf 204807) (lf 204807)) (node (lf 103916399648923) (lf 9529851918) (lf 103916399648923) (lf 103916399648923)) (lf 1876195) (lf 3342673)) (node (node (lf 810731505810817156) (lf 1080989262411497556) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4899528773) (lf 693636809208578070) (lf 4899528773) (lf 4899528773)) (lf 909355) (lf 1144013270325116980)) (node (node (lf 6375612439) (lf 9932922900) (lf 6375612439) (lf 6375612439)) (node (lf 62128917192783) (lf 7010609512704666730528) (lf 62128917192783) (lf 62128917192783)) (lf 1108019663920054450) (lf 1117015861950873696)) (node (node (lf 15839232140) (lf 6936642381429482881036) (lf 15839232140) (lf 15839232140)) (node (lf 66526963769429) (lf 8117504250012521594950) (lf 66526963769429) (lf 66526963769429)) (lf 14093884494345342271550) (lf 131948912164918))) (node (node (node (lf 2885787659) (lf 9150548943038434689100) (lf 2885787659) (lf 2885787659)) (node (lf 4228341815) (lf 972855591146553358) (lf 4228341815) (lf 4228341815)) (lf 9003056068993060733092) (lf 3457381)) (node (node (lf 2214797333) (lf 9372062999808240975958) (lf 2214797333) (lf 2214797333)) (node (lf 15638012101) (lf 8117414151631694954518) (lf 15638012101) (lf 15638012101)) (lf 893005) (lf 139646432886791)) (node (node (lf 1318945) (lf 124804905287706) (lf 1318945) (lf 1318945)) (node (lf 1080987069898653896) (lf 114359947362336) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2023543) (lf 1144013269854765108)) (node (node (lf 12148170899) (lf 7674566187574735667212) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454455960) (lf 127557845188696) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3195157) (lf 1144037459110920246)))) (node (node (node (node (lf 1138821) (lf 1008908577555464250) (lf 1138821) (lf 1138821)) (node (lf 9002857884217955877012) (lf 5534689832924518449166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 69825498701903) (lf 3309873)) (node (node (lf 2214731789) (lf 1035945568885194830) (lf 2214731789) (lf 2214731789)) (node (lf 13624729795) (lf 6936696429023057936404) (lf 13624729795) (lf 13624729795)) (lf 66528037642343) (lf 3449251)) (node (node (lf 102264984453258) (lf 1022398488668962828) (lf 102264984453258) (lf 102264984453258)) (node (lf 114912724082829) (lf 8117288053041151606810) (lf 114912724082829) (lf 114912724082829)) (lf 1974385) (lf 8926167118)) (node (node (lf 1368103) (lf 127558583386160) (lf 1368103) (lf 1368103)) (node (lf 102762089264516544363790356) (lf 120958627840056) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13872496543863466164312) (lf 9371954894725486215220))) (node (node (node (lf 1155205) (lf 9371909862027747311674) (lf 1155205) (lf 1155205)) (node (lf 12416622745) (lf 8117261024846317568014) (lf 12416622745) (lf 12416622745)) (lf 12986944727638820388896) (lf 3195205)) (node (node (lf 12013707411) (lf 1008923970718318676) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 8117423157731438084116) (lf 1630279) (lf 1630279)) (lf 136905372803241) (lf 3539327)) (node (node (lf 6241624097) (lf 1022399588717477908) (lf 6241624097) (lf 6241624097)) (node (lf 8707854109071898083468) (lf 107762474844186) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 679987) (lf 139646903238740)) (node (node (lf 12416524455) (lf 1022438076188426328) (lf 12416524455) (lf 12416524455)) (node (lf 118211661586583) (lf 990896377935134782) (lf 118211661586583) (lf 118211661586583)) (lf 1121530463204868280) (lf 1116994970222805046))) (node (node (node (lf 1187975) (lf 1008918473160114252) (lf 1187975) (lf 1187975)) (node (lf 103366643826842) (lf 103363622961166) (lf 103366643826842) (lf 103366643826842)) (lf 1876069) (lf 3424599)) (node (node (lf 98966248267908) (lf 1117019159478976596) (lf 98966248267908) (lf 98966248267908)) (node (lf 5436416069) (lf 8559982887014198624278) (lf 5436416069) (lf 5436416069)) (lf 1941731) (lf 8926167094)) (node (node (lf 1812127759) (lf 1022435872735952918) (lf 1812127759) (lf 1812127759)) (node (lf 62128917192777) (lf 8117423164328507850784) (lf 62128917192777) (lf 62128917192777)) (lf 8121131093) (lf 1144039658604183652)) (node (node (lf 12752044174) (lf 8117234002149041668108) (lf 12752044174) (lf 12752044174)) (node (lf 123709622509769) (lf 990900775981645894) (lf 123709622509769) (lf 123709622509769)) (lf 17114710206) (lf 125351037141046))) (node (node (node (lf 10403045515) (lf 8486529206778466173004) (lf 10403045515) (lf 10403045515)) (node (lf 1564859) (lf 9530228750) (lf 1564859) (lf 1564859)) (lf 108203214782563847118798886) (lf 3457383)) (node (node (lf 5973155865) (lf 9371972933313251541088) (lf 5973155865) (lf 5973155865)) (node (lf 1663051) (lf 8117423158830949711894) (lf 1663051) (lf 1663051)) (lf 15906676941) (lf 102263641718842)) (node (node (lf 15100813465) (lf 1022418281220735008) (lf 15100813465) (lf 15100813465)) (node (lf 1080987069898621072) (lf 10738188320) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 8121147447) (lf 8486340042399976734772)) (node (node (lf 1482805) (lf 9395634188) (lf 1482805) (lf 1482805)) (lf 14765670554) (lf 3211543) (lf 1080990361923141686)))) (node (node (node (node (lf 1597575) (lf 1116994970222968890) (lf 1597575) (lf 1597575)) (node (lf 31339772698647) (lf 666610816484802574) (lf 31339772698647) (lf 31339772698647)) (lf 6376054863) (lf 3408183)) (node (node (lf 5436088337) (lf 1035951066443415630) (lf 5436088337) (lf 5436088337)) (node (lf 55531042054213) (lf 720657310548230164) (lf 55531042054213) (lf 55531042054213)) (lf 108807456308923179341512744) (lf 3391869)) (node (node (lf 6241394715) (lf 1022418279878557708) (lf 6241394715) (lf 6241394715)) (node (lf 130306155323589) (lf 855768595756875802) (lf 130306155323589) (lf 130306155323589)) (lf 13577312605488510795824) (lf 131950455947342)) (node (node (lf 1035920284480454790) (lf 1044959920871243838) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1761367) (lf 107764756545596) (lf 1761367) (lf 1761367)) (lf 136905775456473) (lf 9371972909123995729972))) (node (node (node (lf 122887) (lf 9150593969139103825978) (lf 122887) (lf 122887)) (node (lf 1116994424494424216) (lf 6936696425724523053070) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 123709622460577) (lf 3227975)) (node (node (lf 14161207443) (lf 1117010363385823316) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821732469624815622) (lf 8117504222524730900500) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9150634525732254580904) (lf 98965106835508)) (node (node (lf 6241624077) (lf 1022418280415428628) (lf 6241624077) (lf 6241624077)) (node (lf 52232104501263) (lf 114359544709146) (lf 52232104501263) (lf 52232104501263)) (lf 2007251) (lf 1008923973335646294)) (node (node (lf 15637881001) (lf 1044959922884509788) (lf 15637881001) (lf 15637881001)) (node (lf 1108004270019068054) (lf 7969930296323065118788) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 208914457788476) (lf 963882476215304246))) (node (node (node (lf 1384581) (lf 963882476215369804) (lf 1384581) (lf 1384581)) (node (lf 4094124085) (lf 104463134605326) (lf 4094124085) (lf 4094124085)) (lf 107598678076771388835266596) (lf 3375457)) (node (node (lf 83573018345606) (lf 1144050653250650196) (lf 83573018345606) (lf 83573018345606)) (node (lf 7047094345) (lf 7010483406417541988374) (lf 7047094345) (lf 7047094345)) (lf 1859787) (lf 126452763508790)) (node (node (lf 6375563279) (lf 1022405086678351898) (lf 6375563279) (lf 6375563279)) (node (lf 101553901350691461298454544) (lf 882793494203629600) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 958517) (lf 1117024657909678192)) (node (node (lf 167129056083984) (lf 7010438364923710062604) (lf 167129056083984) (lf 167129056083984)) (node (lf 136903762043033) (lf 8560262142076933308496) (lf 136903762043033) (lf 136903762043033)) (lf 3514795) (lf 1008923970718318646))) (node (node (node (lf 1155085) (lf 9371981929517390020684) (lf 1155085) (lf 1155085)) (node (lf 12819341497) (lf 6789077440436839301140) (lf 12819341497) (lf 12819341497)) (lf 135805324288167) (lf 3285391)) (node (node (lf 14563877015) (lf 9150666047623862812768) (lf 14563877015) (lf 14563877015)) (node (lf 13758980235) (lf 8117459187627968741398) (lf 13758980235) (lf 13758980235)) (lf 7584211047) (lf 1008908580172857402)) (node (node (lf 2885984291) (lf 1022431475360464928) (lf 2885984291) (lf 2885984291)) (node (lf 5704933443) (lf 103365233573926) (lf 5704933443) (lf 5704933443)) (lf 7986798679) (lf 8855355988668131672116)) (node (node (lf 93091568025196665124454420) (lf 846753702068322316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1810525) (lf 3522845) (lf 1144050653250650166)))) (node (node (node (node (lf 1335443) (lf 1035930175722389562) (lf 1335443) (lf 1335443)) (node (lf 1515577) (lf 7010438366023221690382) (lf 1515577) (lf 1515577)) (lf 53332690051105) (lf 3309881)) (node (node (lf 14026940559) (lf 1080989262411497550) (lf 14026940559) (lf 14026940559)) (node (lf 97926681115941660810297348) (lf 7010591491709087449108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136905372803303) (lf 3506557)) (node (node (lf 4093861901) (lf 124803965763596) (lf 4093861901) (lf 4093861901)) (node (lf 130306155323533) (lf 101165404979226) (lf 130306155323533) (lf 130306155323533)) (lf 132507124990160) (lf 123154362794068)) (node (node (lf 3825541159) (lf 1022435875957178438) (lf 3825541159) (lf 3825541159)) (node (lf 52232641372183) (lf 120958896275516) (lf 52232641372183) (lf 52232641372183)) (lf 136905641238713) (lf 9372026952319524274228))) (node (node (node (lf 1171591) (lf 9150611983537613340730) (lf 1171591) (lf 1171591)) (node (lf 11584834534455803985946) (lf 720654012013346830) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 123709823778976) (lf 3457357)) (node (node (lf 1220629) (lf 1080987063388209236) (lf 1220629) (lf 1220629)) (node (lf 1035937878814244998) (lf 120956211920916) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 893027) (lf 1080962874132037637)) (node (node (lf 4228128795) (lf 1022435872601735188) (lf 4228128795) (lf 4228128795)) (node (lf 53331750412365) (lf 120956614574106) (lf 53331750412365) (lf 53331750412365)) (lf 2023603) (lf 1144031961552699399)) (node (node (lf 15906349197) (lf 5460875833932270125068) (lf 15906349197) (lf 15906349197)) (node (lf 1777753) (lf 118760409858116) (lf 1777753) (lf 1777753)) (lf 1720444884563640414) (lf 5637783606))) (node (node (node (lf 1384601) (lf 1080976068271833164) (lf 1384601) (lf 1384601)) (node (lf 1548475) (lf 108861181181966) (lf 1548475) (lf 1548475)) (lf 128108474179749) (lf 3514795)) (node (node (lf 1677910037) (lf 8855473100950141190230) (lf 1677910037) (lf 1677910037)) (node (lf 14564270279) (lf 87970996813846) (lf 14564270279) (lf 14564270279)) (lf 925805) (lf 131950455947318)) (node (node (lf 6375858199) (lf 1022425977399590938) (lf 6375858199) (lf 6375858199)) (node (lf 123709085556881) (lf 891800693458386976) (lf 123709085556881) (lf 123709085556881)) (lf 16712114405) (lf 1144050653250650119)) (node (node (lf 3959857203) (lf 84671790792716) (lf 3959857203) (lf 3959857203)) (node (lf 1008925627905540248) (lf 13959413840) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227913) (lf 1144031961552699446))) (node (node (node (lf 1171471) (lf 117653516222542) (lf 1171471) (lf 1171471)) (node (lf 12752224440) (lf 8117243013746342936596) (lf 12752224440) (lf 12752224440)) (lf 9076870068535266394310) (lf 3359091)) (node (node (lf 12416458905) (lf 9371981942711529554020) (lf 12416458905) (lf 12416458905)) (node (lf 42336231399437) (lf 114359276273686) (lf 42336231399437) (lf 42336231399437)) (lf 7449927759) (lf 1116994971095728186)) (node (node (lf 12013854883) (lf 1044959918857977888) (lf 12013854883) (lf 12013854883)) (node (lf 1728707) (lf 13153894448) (lf 1728707) (lf 1728707)) (lf 16712130791) (lf 1026919677798547508)) (node (node (lf 101716973625493) (lf 104463000387596) (lf 101716973625493) (lf 101716973625493)) (lf 794717) (lf 3490079) (lf 8265060181606887161914))))) (node (node (node (node (node (lf 286727) (lf 9371864826031473524794) (lf 286727) (lf 286727)) (node (lf 6936804533563976614036) (lf 120955675049996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15034196172) (lf 3162411)) (node (node (lf 2214731791) (lf 136347495596110) (lf 2214731791) (lf 2214731791)) (node (lf 13356277955) (lf 693635712783958036) (lf 13356277955) (lf 13356277955)) (lf 62129454243941) (lf 3375481)) (node (node (lf 3959644171) (lf 9372026979807314968678) (lf 3959644171) (lf 3959644171)) (node (lf 100344827939109294114947140) (lf 10067099670) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114718439) (lf 1080976069681348684)) (node (node (lf 12148088997) (lf 1044959919260631078) (lf 12148088997) (lf 12148088997)) (node (lf 48933972254741) (lf 107764488110136) (lf 48933972254741) (lf 48933972254741)) (lf 1144050661371723990) (lf 8412724202890844700724))) (node (node (node (lf 172037) (lf 8412679170193105797178) (lf 172037) (lf 172037)) (node (lf 11511308765289750265880) (lf 5903651735997144842254) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 12986944728738600517712) (lf 3522875)) (node (node (lf 1543675923) (lf 1117024657037197390) (lf 1543675923) (lf 1543675923)) (node (lf 1026930679425286276) (lf 846758100114833428) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 136905372803301) (lf 3441023)) (node (node (lf 6241394709) (lf 1022431474152505358) (lf 6241394709) (lf 6241394709)) (node (lf 8707800064226900869260) (lf 855768597904474138) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 958515) (lf 131950455947348)) (node (node (lf 7046832169) (lf 124808529166416) (lf 7046832169) (lf 7046832169)) (node (lf 119311441748119) (lf 114361960628286) (lf 119311441748119) (lf 119311441748119)) (lf 1121531563521802424) (lf 1026922976333217846))) (node (node (node (lf 598023) (lf 9150666026733141884986) (lf 598023) (lf 598023)) (node (lf 105015911276699) (lf 101164599672846) (lf 105015911276699) (lf 105015911276699)) (lf 1892579) (lf 3424597)) (node (node (lf 83572884127876) (lf 1117018059967332436) (lf 83572884127876) (lf 83572884127876)) (node (lf 5436416071) (lf 7969687076654419230742) (lf 5436416071) (lf 5436416071)) (lf 811051) (lf 1144013270459334708)) (node (node (lf 4228128783) (lf 15234924564) (lf 4228128783) (lf 4228128783)) (node (lf 53331750395977) (lf 8117414157129253093408) (lf 53331750395977) (lf 53331750395977)) (lf 2007157) (lf 1144037459715145824)) (node (node (lf 129754989887628) (lf 7010429357724455305228) (lf 129754989887628) (lf 129754989887628)) (node (lf 66526426865737) (lf 114362497499206) (lf 66526426865737) (lf 66526426865737)) (lf 17114775790) (lf 136347495546934))) (node (node (node (lf 9597722763) (lf 9371909871923351961676) (lf 9597722763) (lf 9597722763)) (node (lf 69823216705591) (lf 118756785979406) (lf 69823216705591) (lf 69823216705591)) (lf 9003074083391570215076) (lf 3359079)) (node (node (lf 3825410069) (lf 8486529217773582450784) (lf 3825410069) (lf 3825410069)) (node (lf 14564335817) (lf 846759199626461206) (lf 14564335817) (lf 14564335817)) (lf 16175177957) (lf 139647037456438)) (node (node (lf 794657) (lf 1044959918455324698) (lf 794657) (lf 794657)) (node (lf 1008921229187940496) (lf 972865486751203360) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8523817079) (lf 7527109350565335220276)) (node (node (lf 12550824099) (lf 8117288045344570212364) (lf 12550824099) (lf 12550824099)) (node (lf 14832787611) (lf 14764720220) (lf 14832787611) (lf 14832787611)) (lf 3277077) (lf 1080989262411497526)))) (node (node (node (node (lf 1204357) (lf 1026922976333381690) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424645268) (lf 5682263785514463297550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510338127) (lf 3375413)) (node (node (lf 3288473613) (lf 1080981565829988430) (lf 3288473613) (lf 3288473613)) (node (lf 14161600707) (lf 7010483405318030360596) (lf 14161600707) (lf 14161600707)) (lf 66528037642341) (lf 3187075)) (node (node (lf 2214813717) (lf 1022401787203895308) (lf 2214813717) (lf 2214813717)) (node (lf 112713566560397) (lf 720660609083113498) (lf 112713566560397) (lf 112713566560397)) (lf 62129454063665) (lf 9060384846)) (node (node (lf 56628540153895) (lf 1859632) (lf 56628540153895) (lf 56628540153895)) (node (lf 102762974726248130400632852) (lf 12348801080) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13872496543863466164280) (lf 8486529193584326639668))) (node (node (node (lf 1220741) (lf 8412724206189379584058) (lf 1220741) (lf 1220741)) (node (lf 16711622837) (lf 693632414249074702) (lf 16711622837) (lf 16711622837)) (lf 123709890961617) (lf 3260741)) (node (node (lf 14161191059) (lf 1026938369496236116) (lf 14161191059) (lf 14161191059)) (node (lf 47834057990211) (lf 855765299369590804) (lf 47834057990211) (lf 47834057990211)) (lf 9150666052579048063176) (lf 8926167047)) (node (node (lf 4093812749) (lf 1022401787740766228) (lf 4093812749) (lf 4093812749)) (node (lf 52232238784583) (lf 891797394923503642) (lf 52232238784583) (lf 52232238784583)) (lf 13651122103079349665842) (lf 139647037456468)) (node (node (lf 15637749927) (lf 124809066037336) (lf 15637749927) (lf 15637749927)) (node (lf 135804116066455) (lf 120959030493246) (lf 135804116066455) (lf 135804116066455)) (lf 208914994790492) (lf 1144016568389681206))) (node (node (node (lf 1253511) (lf 1080976068271784012) (lf 1253511) (lf 1253511)) (node (lf 104466155454618) (lf 7969849201842958352398) (lf 104466155454618) (lf 104466155454618)) (lf 57731139018789) (lf 3277145)) (node (node (lf 1237015) (lf 1144040757645852756) (lf 1237015) (lf 1237015)) (node (lf 5973286981) (lf 84672461881366) (lf 5973286981) (lf 5973286981)) (lf 1941707) (lf 9060384822)) (node (node (lf 4228079639) (lf 1022438071759241238) (lf 4228079639) (lf 4228079639)) (node (lf 62128917192721) (lf 855771896439357472) (lf 62128917192721) (lf 62128917192721)) (lf 8121131061) (lf 1144039658738401380)) (node (node (lf 15973466278) (lf 666609716973174796) (lf 15973466278) (lf 15973466278)) (node (lf 136904298930391) (lf 120959567364166) (lf 136904298930391) (lf 136904298930391)) (lf 140204243271870) (lf 131948912214070))) (node (node (node (lf 13624270987) (lf 8855464088253328293964) (lf 13624270987) (lf 13624270987)) (node (lf 17114325179) (lf 127552879132686) (lf 17114325179) (lf 17114325179)) (lf 108203214755541699262988326) (lf 3211625)) (node (node (lf 10268893333) (lf 8855473106447699329120) (lf 10268893333) (lf 10268893333)) (node (lf 5302231115) (lf 855766398881218582) (lf 5302231115) (lf 5302231115)) (lf 1941733) (lf 102263507550266)) (node (node (lf 15100813457) (lf 1022420480244023328) (lf 15100813457) (lf 15100813457)) (node (lf 8855446076609772716176) (lf 127554087092256) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8523800679) (lf 8855274923874838855732)) (node (node (lf 33538930286629) (lf 101164465455116) (lf 33538930286629) (lf 33538930286629)) (lf 14765605018) (lf 3293463) (lf 1144040757645852726)))) (node (node (node (node (lf 1204363) (lf 1144016568389845050) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407855638) (lf 81373390077966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8523604055) (lf 3424567)) (node (node (lf 5436219409) (lf 1080987063388209230) (lf 5436219409) (lf 5436219409)) (node (lf 55531042086981) (lf 87970862596116) (lf 55531042086981) (lf 55531042086981)) (lf 132506789404901) (lf 3416479)) (node (node (lf 1812111373) (lf 1022420478901846028) (lf 1812111373) (lf 1812111373)) (node (lf 114912724033677) (lf 84668703965210) (lf 114912724033677) (lf 114912724033677)) (lf 1085498367919587536) (lf 136347495546887)) (node (node (lf 1384489) (lf 15235268670) (lf 1384489) (lf 1384489)) (node (lf 52232775721031) (lf 108864268189756) (lf 52232775721031) (lf 52232775721031)) (lf 136905775456441) (lf 8855473082258443518004))) (node (node (node (lf 188423) (lf 9371954898024021098554) (lf 188423) (lf 188423)) (node (lf 1531963) (lf 7010483402019495477262) (lf 1531963) (lf 1531963)) (lf 123709823844560) (lf 3342663)) (node (node (lf 12013756563) (lf 1144031961552699476) (lf 12013756563) (lf 12013756563)) (node (lf 127008023060679) (lf 114359142055956) (lf 127008023060679) (lf 127008023060679)) (lf 9150666052579047833768) (lf 98961684070407)) (node (node (lf 10478164998020239933460) (lf 1022420479438716948) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 100949364644900102929465414) (lf 972862188216320026) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2007219) (lf 1026938369496236039)) (node (node (lf 1342104577679573002) (lf 15235514460) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 9076770979996205891734) (lf 8560226106682844512324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1711431637323710524) (lf 1026932871938015286))) (node (node (node (lf 1253521) (lf 1008918473160163404) (lf 1253521) (lf 1253521)) (node (lf 499771) (lf 107761669537806) (lf 499771) (lf 499771)) (lf 130307766132933) (lf 3408225)) (node (node (lf 963853893275631750) (lf 8486511197877514797142) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7047159881) (lf 7969714098252183502870) (lf 7047159881) (lf 7047159881)) (lf 130857723248842) (lf 131948911968261)) (node (node (lf 6375858203) (lf 124804904910874) (lf 6375858203) (lf 6375858203)) (node (lf 101553901350691461164236816) (lf 8560172043696106668064) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7852564565) (lf 1117024658043895920)) (node (node (lf 1369155862660448272) (lf 82472767504396) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 136904298930377) (lf 118761215164496) (lf 136904298930377) (lf 136904298930377)) (lf 3383707) (lf 1026938369496236086))) (node (node (node (lf 13758472331) (lf 9150666036628746534988) (lf 13758472331) (lf 13758472331)) (node (lf 12819341473) (lf 6936651393026784149524) (lf 12819341473) (lf 12819341473)) (lf 128108608413863) (lf 3408241)) (node (node (lf 10805780629) (lf 9372026976508780085344) (lf 10805780629) (lf 10805780629)) (node (lf 1663171) (lf 891795195900248086) (lf 1663171) (lf 1663171)) (lf 8523751535) (lf 1026922978548154426)) (node (node (lf 3422855203) (lf 1022435873407041568) (lf 3422855203) (lf 3422855203)) (node (lf 5704933395) (lf 120957419880486) (lf 5704933395) (lf 5704933395)) (lf 7986798647) (lf 1008905279020580916)) (node (node (lf 101716973740197) (lf 103363488743436) (lf 101716973740197) (lf 101716973740197)) (lf 53332555767885) (lf 3359007) (lf 918836583800078394)))) (node (node (node (node (lf 1597587) (lf 1080966172667183162) (lf 1597587) (lf 1597587)) (node (lf 66524279136309) (lf 7969669057857863204878) (lf 66524279136309) (lf 66524279136309)) (lf 53332690018385) (lf 3359035)) (node (node (lf 10805715085) (lf 1117018059967332430) (lf 10805715085) (lf 10805715085)) (node (lf 125907840311491) (lf 828743701605318676) (lf 125907840311491) (lf 125907840311491)) (lf 132506789404873) (lf 3539325)) (node (node (lf 6241345549) (lf 1044959917515800588) (lf 6241345549) (lf 6241345549)) (node (lf 121509793800333) (lf 846761398649716762) (lf 121509793800333) (lf 121509793800333)) (lf 132507124957392) (lf 125353251864660)) (node (node (lf 7046766631) (lf 1022438074980466758) (lf 7046766631) (lf 7046766631)) (node (lf 103367511432038939215151174) (lf 12617236540) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905641107641) (lf 918836583665713206))) (node (node (node (lf 1237127) (lf 9371972912422530613306) (lf 1237127) (lf 1237127)) (node (lf 11584825526706189451290) (lf 87970459942926) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123709555343520) (lf 3359055)) (node (node (lf 5704458261) (lf 1117015860944044116) (lf 5704458261) (lf 5704458261)) (node (lf 8486466154191170060422) (lf 9932881940) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 892971) (lf 1080962875541815348)) (node (node (lf 6375612443) (lf 1022438071625023508) (lf 6375612443) (lf 6375612443)) (node (lf 62127843434573) (lf 10335535130) (lf 62127843434573) (lf 62127843434573)) (lf 1859795) (lf 1144031962157006934)) (node (node (lf 12617810060) (lf 5903597691702104670220) (lf 12617810060) (lf 12617810060)) (node (lf 53332287348821) (lf 120959433146436) (lf 53332287348821) (lf 53332287348821)) (lf 1720444884563640382) (lf 117653516173366))) (node (node (node (lf 1646745) (lf 1117004865827668044) (lf 1646745) (lf 1646745)) (node (lf 12685107381) (lf 8117504219226196017166) (lf 12685107381) (lf 12685107381)) (lf 134705543946405) (lf 3375461)) (node (node (lf 2214797335) (lf 9371981935014948159574) (lf 2214797335) (lf 2214797335)) (node (lf 15638012103) (lf 855766396733620246) (lf 15638012103) (lf 15638012103)) (lf 7584194637) (lf 136348368306230)) (node (node (lf 6375858191) (lf 1022431474957811738) (lf 6375858191) (lf 6375858191)) (node (lf 132505178579089) (lf 8560181050895361425440) (lf 132505178579089) (lf 132505178579089)) (lf 16712114357) (lf 1008905279020384308)) (node (node (lf 3959873587) (lf 720652909414711308) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454570648) (lf 127557308317776) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3260681) (lf 1035951066443415606))) (node (node (node (lf 5301739535) (lf 123151745450062) (lf 5301739535) (lf 5301739535)) (node (lf 12752224416) (lf 675621314274443284) (lf 12752224416) (lf 12752224416)) (lf 9076870068535266394278) (lf 3391859)) (node (node (lf 14563942553) (lf 9150666049822886068324) (lf 14563942553) (lf 14563942553)) (node (lf 51132727140421) (lf 972859989193064470) (lf 51132727140421) (lf 51132727140421)) (lf 8523735119) (lf 1144016568860000314)) (node (node (lf 1351717) (lf 15235022880) (lf 1351717) (lf 1351717)) (node (lf 1728659) (lf 14496235568) (lf 1728659) (lf 1728659)) (lf 16712130775) (lf 1080962874132299828)) (node (node (lf 134702591025317) (lf 107761535320076) (lf 134702591025317) (lf 134702591025317)) (lf 6241820749) (lf 3522847) (lf 8412634134196832010298))))) (node (node (node (node (node (lf 548871) (lf 102260219166778) (lf 548871) (lf 548871)) (node (lf 9002857885867424759972) (lf 9396011020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 69825498701911) (lf 3178801)) (node (node (lf 3288473615) (lf 1008923970718318670) (lf 3288473615) (lf 3288473615)) (node (lf 13624713411) (lf 84672327663636) (lf 13624713411) (lf 13624713411)) (lf 66527500755045) (lf 3408249)) (node (node (lf 12550627475) (lf 9372063008604333998182) (lf 12550627475) (lf 12550627475)) (node (lf 100344827939107644646129676) (lf 127553416003606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1958119) (lf 1144026464464650316)) (node (node (lf 15369412773) (lf 124808529051696) (lf 15369412773) (lf 15369412773)) (node (lf 51132995510293) (lf 114361557975096) (lf 51132995510293) (lf 51132995510293)) (lf 2039929) (lf 8855446060660679245876))) (node (node (node (lf 303109) (lf 8486466146488078221370) (lf 303109) (lf 303109)) (node (lf 11511308765289616048152) (lf 7010456380421731205134) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 12986944728738600517664) (lf 3350935)) (node (node (lf 10134659219) (lf 1144046255204073550) (lf 10134659219) (lf 10134659219)) (node (lf 1026932878448541828) (lf 8560136008302017871892) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 136904835899593) (lf 3473791)) (node (node (lf 4093911053) (lf 124804099981326) (lf 4093911053) (lf 4093911053)) (node (lf 8707854109071898132620) (lf 8560145018799807512602) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974931) (lf 136348368306260)) (node (node (lf 7046897705) (lf 1044959922079203408) (lf 7046897705) (lf 7046897705)) (node (lf 119311441649815) (lf 972881979425620030) (lf 119311441649815) (lf 119311441649815)) (lf 9187586568371679461560) (lf 1035930175722176566))) (node (node (node (lf 598057) (lf 9372026955618059157562) (lf 598057) (lf 598057)) (node (lf 104466222637234) (lf 8117414147233648443406) (lf 104466222637234) (lf 104466222637234)) (lf 1859779) (lf 3490133)) (node (node (lf 810731505810817156) (lf 1144039658134208596) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5973286983) (lf 8117261029244364079126) (lf 5973286983) (lf 5973286983)) (lf 13355938164704931299370) (lf 112159112134710)) (node (node (lf 6375612431) (lf 1022425977131155478) (lf 6375612431) (lf 6375612431)) (node (lf 62128917192781) (lf 846764697184600096) (lf 62128917192781) (lf 62128917192781)) (lf 991349) (lf 1080989263820882020)) (node (node (lf 12819161231) (lf 7231790286609372577804) (lf 12819161231) (lf 12819161231)) (node (lf 66526426865689) (lf 972886377472131142) (lf 66526426865689) (lf 66526426865689)) (lf 140204243271870) (lf 139646433083446))) (node (node (node (lf 10403029131) (lf 9150593979034708475980) (lf 10403029131) (lf 10403029131)) (node (lf 8523341883) (lf 990869989656068110) (lf 8523341883) (lf 8523341883)) (lf 1892455) (lf 3408231)) (node (node (lf 3825475609) (lf 8855464099248444571744) (lf 3825475609) (lf 3825475609)) (node (lf 15638077641) (lf 103364159832086) (lf 15638077641) (lf 15638077641)) (lf 16175177933) (lf 918836587491065914)) (node (node (lf 6509830169) (lf 15234973722) (lf 6509830169) (lf 6509830169)) (node (lf 1080978823225868432) (lf 118757993938976) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8121147495) (lf 837768491972378676)) (node (node (lf 12550824083) (lf 720652912501719052) (lf 12550824083) (lf 12550824083)) (node (lf 14832722075) (lf 127558113624156) (lf 14832722075) (lf 14832722075)) (lf 3326229) (lf 1117018059967332406)))) (node (node (node (node (lf 1138823) (lf 1035930175722340410) (lf 1138823) (lf 1138823)) (node (lf 31339772796967) (lf 5903624714399380570126) (lf 31339772796967) (lf 31339772796967)) (lf 8523620447) (lf 3424565)) (node (node (lf 5435957261) (lf 1117010363385823310) (lf 5435957261) (lf 5435957261)) (node (lf 8338874188302428700867) (lf 7674566191972782178324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66527500738633) (lf 3219847)) (node (node (lf 2214813709) (lf 1022405085738827788) (lf 2214813709) (lf 2214813709)) (node (lf 121509793849485) (lf 87971265249306) (lf 121509793849485) (lf 121509793849485)) (lf 13577312605488510992464) (lf 117656804573262)) (node (node (lf 56628540137507) (lf 15235219512) (lf 56628540137507) (lf 56628540137507)) (node (lf 102762974726246480931749908) (lf 104466221613116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 13872496543863466033208) (lf 8855464075059188760628))) (node (node (node (lf 1351813) (lf 8486511182484352008250) (lf 1351813) (lf 1351813)) (node (lf 16711622825) (lf 84671925010446) (lf 16711622825) (lf 16711622825)) (lf 123709890961569) (lf 3162439)) (node (node (lf 10403111059) (lf 1035945568885194836) (lf 10403111059) (lf 10403111059)) (node (lf 56630687948871) (lf 104463537258516) (lf 56630687948871) (lf 56630687948871)) (lf 9150666052579048063144) (lf 98964972421172)) (node (node (lf 6241296397) (lf 1022405086275698708) (lf 6241296397) (lf 6241296397)) (node (lf 44535523106831) (lf 108861986488346) (lf 44535523106831) (lf 44535523106831)) (lf 2023669) (lf 1008923970718318597)) (node (node (lf 12416524453) (lf 1044959922616074328) (lf 12416524453) (lf 12416524453)) (node (lf 1108004270019068102) (lf 12751454270) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 208914994790460) (lf 112155421147190))) (node (node (node (lf 1646727) (lf 1117004865827618892) (lf 1646727) (lf 1646727)) (node (lf 1548349) (lf 8117423154432903200782) (lf 1548349) (lf 1548349)) (lf 107598678076773038304280644) (lf 3342681)) (node (node (lf 5838921751) (lf 1117024657037197396) (lf 5838921751) (lf 5838921751)) (node (lf 7047028805) (lf 6789122477532624715798) (lf 7047028805) (lf 7047028805)) (lf 1958115) (lf 117656670355510)) (node (node (lf 6375563287) (lf 124804636852246) (lf 6375563287) (lf 6375563287)) (node (lf 101553310987325458780586000) (lf 104464342564896) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 958565) (lf 1080990363466727526)) (node (node (lf 15973269646) (lf 81373255860236) (lf 15973269646) (lf 15973269646)) (node (lf 123709622509721) (lf 13288325190) (lf 123709622509721) (lf 123709622509721)) (lf 3162371) (lf 136347495596086))) (node (node (node (lf 13624369291) (lf 9150611993433217990732) (lf 13624369291) (lf 13624369291)) (node (lf 2089151) (lf 5682272796012252938260) (lf 2089151) (lf 2089151)) (lf 131407277777095) (lf 3309929)) (node (node (lf 10805780631) (lf 9150621011627589025888) (lf 10805780631) (lf 10805780631)) (node (lf 13758980291) (lf 8560145016600784257046) (lf 13758980291) (lf 13758980291)) (lf 1941709) (lf 102263641767994)) (node (node (lf 123156108083344) (lf 1022424878290599968) (lf 123156108083344) (lf 123156108083344)) (node (lf 1728595) (lf 103365099356196) (lf 1728595) (lf 1728595)) (lf 8523800663) (lf 9371783757939645825076)) (node (node (lf 31339638464533) (lf 7010609501709550452748) (lf 31339638464533) (lf 31339638464533)) (lf 120960373571738) (lf 3375389) (lf 1117024657037197366)))) (node (node (node (node (lf 1335435) (lf 1008908577555513402) (lf 1335435) (lf 1335435)) (node (lf 93696104730989123407757334) (lf 5903633721598635327502) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8523604047) (lf 3227961)) (node (node (lf 9731956877) (lf 1117015860944044110) (lf 9731956877) (lf 9731956877)) (node (lf 97926090784102505085681668) (lf 90169885884436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136904835916005) (lf 3441021)) (node (node (lf 4093861909) (lf 1022431474018287628) (lf 4093861909) (lf 4093861909)) (node (lf 130306960662733) (lf 10335158298) (lf 130306960662733) (lf 130306960662733)) (lf 132507124990184) (lf 139647037456462)) (node (node (lf 2751782949) (lf 15235317828) (lf 2751782949) (lf 2751782949)) (node (lf 52232775720983) (lf 114361826410556) (lf 52232775720983) (lf 52232775720983)) (lf 136905775325369) (lf 9150620987438333214772))) (node (node (node (lf 319495) (lf 8486529196882861523002) (lf 319495) (lf 319495)) (node (lf 11584834534455804051498) (lf 7969714093854136991758) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1013430876934635680) (lf 3375437)) (node (node (lf 14161240211) (lf 1026943867054456916) (lf 14161240211) (lf 14161240211)) (node (lf 127008023044291) (lf 972858889681436692) (lf 127008023044291) (lf 127008023044291)) (lf 9150666052578913616040) (lf 1008905281637974068)) (node (node (lf 2214813719) (lf 1022425976996937748) (lf 2214813719) (lf 2214813719)) (node (lf 100949364644900102929465358) (lf 118757591285786) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023651) (lf 1080981567239487574)) (node (node (lf 12684927117) (lf 1859678) (lf 12684927117) (lf 12684927117)) (node (lf 1108004270018969750) (lf 114362363281476) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1711431637323710524) (lf 1080976068271767606))) (node (node (node (lf 1384593) (lf 1026932871938080844) (lf 1384593) (lf 1384593)) (node (lf 499765) (lf 8117459183229922230286) (lf 499765) (lf 499765)) (lf 134705812644037) (lf 3440993)) (node (node (lf 117657945956486) (lf 8855446079352376918102) (lf 117657945956486) (lf 117657945956486)) (node (lf 13490512069) (lf 8117288050842128351254) (lf 13490512069) (lf 13490512069)) (lf 1941613) (lf 131950321729590)) (node (node (lf 4228046863) (lf 1022418280818081818) (lf 4228046863) (lf 4228046863)) (node (lf 123709085556937) (lf 107762877497376) (lf 123709085556937) (lf 123709085556937)) (lf 7852564533) (lf 1144046255808168048)) (node (node (lf 1466419) (lf 8117261023746805940236) (lf 1466419) (lf 1466419)) (node (lf 136904298930329) (lf 990906273539784784) (lf 136904298930329) (lf 136904298930329)) (lf 3178761) (lf 1035945568885194806))) (node (node (node (lf 13758505101) (lf 9372026965513663807564) (lf 13758505101) (lf 13758505101)) (node (lf 12819308705) (lf 7010438369321756573716) (lf 12819308705) (lf 12819308705)) (lf 131407143297191) (lf 3457393)) (node (node (lf 12416393365) (lf 9372063005305799114848) (lf 12416393365) (lf 12416393365)) (node (lf 1663115) (lf 8117504223624242528278) (lf 1663115) (lf 1663115)) (lf 7584211023) (lf 1080966174076698682)) (node (node (lf 11208532131) (lf 1022438072430329888) (lf 11208532131) (lf 11208532131)) (node (lf 1761491) (lf 12616958000) (lf 1761491) (lf 1761491)) (lf 7986667575) (lf 1080962874132250676)) (node (node (lf 103916265447573) (lf 8117423153333391573004) (lf 103916265447573) (lf 103916265447573)) (lf 6510321749) (lf 3408159) (lf 918836584202731578)))) (node (node (node (node (lf 1597603) (lf 1116994970223018042) (lf 1597603) (lf 1597603)) (node (lf 66524279136281) (lf 8117243010447808053262) (lf 66524279136281) (lf 66524279136281)) (lf 53332690018337) (lf 3391803)) (node (node (lf 14026940557) (lf 1080990361923141710) (lf 14026940557) (lf 14026940557)) (node (lf 125907840344261) (lf 101165002326036) (lf 125907840344261) (lf 125907840344261)) (lf 132506789404841) (lf 3359103)) (node (node (lf 6241624091) (lf 15234859020) (lf 6241624091) (lf 6241624091)) (node (lf 130306960629901) (lf 103364428267546) (lf 130306960629901) (lf 130306960629901)) (lf 132506990739664) (lf 125351037140999)) (node (node (lf 3288670245) (lf 124807858077766) (lf 3288670245) (lf 3288670245)) (node (lf 103367511432038939215151126) (lf 127555966140476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136904835801273) (lf 102259816349750))) (node (node (node (lf 1368199) (lf 8855473085556978401338) (lf 1368199) (lf 1368199)) (node (lf 11584834533905444192282) (lf 90169483231246) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 827491) (lf 3457359)) (node (node (lf 5704687637) (lf 1144037459110920276) (lf 5704687637) (lf 5704687637)) (node (lf 1035945575462789254) (lf 127553281785876) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 909411) (lf 1080962874132037639)) (node (node (lf 2214780943) (lf 124804502634516) (lf 2214780943) (lf 2214780943)) (node (lf 44535523155985) (lf 127553684439066) (lf 44535523155985) (lf 44535523155985)) (lf 1859763) (lf 1026943867054456839)) (node (node (lf 15839232164) (lf 639588116121894924) (lf 15839232164) (lf 15839232164)) (node (lf 66526426882133) (lf 13154107460) (lf 66526426882133) (lf 66526426882133)) (lf 1720444884563509310) (lf 123151745400886))) (node (node (node (lf 1646761) (lf 1144026463994544204) (lf 1646761) (lf 1646761)) (node (lf 1548469) (lf 936826794127523854) (lf 1548469) (lf 1548469)) (lf 9003074085041039229124) (lf 3391845)) (node (node (lf 3825410071) (lf 9150666042126304673878) (lf 3825410071) (lf 3825410071)) (node (lf 14027399365) (lf 10066722838) (lf 14027399365) (lf 14027399365)) (lf 893029) (lf 139646432886789)) (node (node (lf 10551960966120767406094) (lf 1022435873004388378) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 132506252353737) (lf 108862389141536) (lf 132506252353737) (lf 132506252353737)) (lf 16443547829) (lf 1026919677798301748)) (node (node (lf 12550840499) (lf 6936696424625011425292) (lf 12550840499) (lf 12550840499)) (node (lf 1117012018962432152) (lf 120960775323736) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3293449) (lf 1080987063388209206))) (node (node (node (lf 79174434898054) (lf 125351037141070) (lf 79174434898054) (lf 79174434898054)) (node (lf 12752191648) (lf 82473304375316) (lf 12752191648) (lf 12752191648)) (lf 9076843046387410583718) (lf 3424627)) (node (node (lf 14564139161) (lf 9372026978707803340900) (lf 14564139161) (lf 14564139161)) (node (lf 44535388872717) (lf 118757322850326) (lf 44535388872717) (lf 44535388872717)) (lf 16175194343) (lf 1144016568994218042)) (node (node (lf 10773132748219717271556) (lf 15235055652) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 48933972369477) (lf 14764703792) (lf 48933972369477) (lf 48933972369477)) (lf 17114783975) (lf 1116991671688134708)) (node (node (lf 134702591025301) (lf 108861046964236) (lf 134702591025301) (lf 134702591025301)) (lf 761941) (lf 3195173) (lf 8486421110491804434490))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963872580610670650) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002857885867424759956) (lf 127552744914956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510338135) (lf 3244337)) (node (node (lf 5435957263) (lf 1026938369496236110) (lf 5435957263) (lf 5435957263)) (node (lf 14161584323) (lf 6789122476433113088020) (lf 14161584323) (lf 14161584323)) (lf 57731273498665) (lf 3424633)) (node (node (lf 12550627467) (lf 9372063014101892137072) (lf 12550627467) (lf 12550627467)) (node (lf 100344827939109294114897932) (lf 7010483408616565243930) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2089199) (lf 1144026464598868044)) (node (node (lf 8412526037914533249156) (lf 124809065988144) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 102762974726248130400632900) (lf 118759604551736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66527500640313) (lf 9150593965840568942644))) (node (node (node (lf 565253) (lf 8855401027962940342330) (lf 565253) (lf 565253)) (node (lf 12416622761) (lf 7969687072256372719630) (lf 12416622761) (lf 12416622761)) (lf 12986944728738600452128) (lf 3547567)) (node (node (lf 10403094675) (lf 1144050653250650190) (lf 10403094675) (lf 10403094675)) (node (lf 1026932878649892996) (lf 103364025614356) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 136905372803273) (lf 3506559)) (node (node (lf 6241394701) (lf 15234875406) (lf 6241394701) (lf 6241394701)) (node (lf 8707854107422429315212) (lf 104463939911706) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974899) (lf 136347495596039)) (node (node (lf 11342766245) (lf 15235416144) (lf 11342766245) (lf 11342766245)) (node (lf 135804250415255) (lf 118760007204926) (lf 135804250415255) (lf 135804250415255)) (lf 1121531562716496056) (lf 1080966172666970166))) (node (node (node (lf 79791760605869320014184452) (lf 112155823816780) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 104466222637210) (lf 846754801579950094) (lf 104466222637210) (lf 104466222637210)) (lf 1859747) (lf 3359063)) (node (node (lf 98966046916740) (lf 1080990361923141716) (lf 98966046916740) (lf 98966046916740)) (node (lf 7047028807) (lf 693636812295585814) (lf 7047028807) (lf 7047028807)) (lf 1958125) (lf 8926117942)) (node (node (lf 6375858209) (lf 1022431474689376278) (lf 6375858209) (lf 6375858209)) (node (lf 53331750395921) (lf 103364830920736) (lf 53331750395921) (lf 53331750395921)) (lf 8121131109) (lf 1117018059967332359)) (node (node (lf 16040583311) (lf 7674512144379207122956) (lf 16040583311) (lf 16040583311)) (node (lf 103971162662587912732344344) (lf 118760544075846) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17114775742) (lf 123151745450038))) (node (node (node (lf 13624254603) (lf 9371954907919625748556) (lf 13624254603) (lf 13624254603)) (node (lf 8523341879) (lf 120955809267726) (lf 8523341879) (lf 8523341879)) (lf 108203214782563847118798918) (lf 3424615)) (node (node (lf 5972959257) (lf 9150612004428334268512) (lf 5972959257) (lf 5972959257)) (node (lf 15638143177) (lf 7969849206241004863510) (lf 15638143177) (lf 15638143177)) (lf 1974509) (lf 918836587625283642)) (node (node (lf 6509830161) (lf 124805307564064) (lf 6509830161) (lf 6509830161)) (node (lf 1080987069898653840) (lf 120957017227296) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8121147479) (lf 8264979113515059462196)) (node (node (lf 837768498751226002) (lf 87970325725196) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14765670602) (lf 15570108510) (lf 14765670602) (lf 14765670602)) (lf 3162391) (lf 1144039658134208566)))) (node (node (node (node (lf 1204359) (lf 1080966172667134010) (lf 1204359) (lf 1204359)) (node (lf 34638441930775) (lf 7010429358823966933006) (lf 34638441930775) (lf 34638441930775)) (lf 69825364418639) (lf 3506485)) (node (node (lf 3288604689) (lf 1144031961552699470) (lf 3288604689) (lf 3288604689)) (node (lf 1613893) (lf 8117288049742616723476) (lf 1613893) (lf 1613893)) (lf 66527500738601) (lf 3375485)) (node (node (lf 4093911067) (lf 1022407284762116108) (lf 4093911067) (lf 4093911067)) (node (lf 121510062301381) (lf 91269800181786) (lf 121510062301381) (lf 121510062301381)) (lf 13577312605488510992432) (lf 123154362794062)) (node (node (lf 15503532199) (lf 15235252284) (lf 15503532199) (lf 15503532199)) (node (lf 102762974726248130400518164) (lf 882808887366418492) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 13872496542763149099064) (lf 9150611980239078457396))) (node (node (node (lf 1613957) (lf 8855446063959214129210) (lf 1613957) (lf 1613957)) (node (lf 16711622809) (lf 720654008926339086) (lf 16711622809) (lf 16711622809)) (lf 123709890896033) (lf 3211591)) (node (node (lf 12013723795) (lf 1080981565829988436) (lf 12013723795) (lf 12013723795)) (node (lf 98530627489893313900199942) (lf 107762072190996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8855486620552901755048) (lf 837768495663366196)) (node (node (lf 6241624085) (lf 124804502257684) (lf 6241624085) (lf 6241624085)) (node (lf 52232238784527) (lf 936833391197290522) (lf 52232238784527) (lf 52232238784527)) (lf 2007267) (lf 1008923970718318599)) (node (node (lf 15637749925) (lf 15235481688) (lf 15637749925) (lf 15637749925)) (node (lf 972895731106496662) (lf 108864805060676) (lf 972895731106496662) (lf 972895731106496662)) (lf 208914994659388) (lf 112155823800374))) (node (node (node (lf 1253509) (lf 1144026463994495052) (lf 1253509) (lf 1253509)) (node (lf 4094124085) (lf 855762000834707470) (lf 4094124085) (lf 4094124085)) (lf 107598678076773038304280612) (lf 3318163)) (node (node (lf 84023517546404981246148614) (lf 1144046255204073556) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5973352521) (lf 6936696430122569564182) (lf 5973352521) (lf 5973352521)) (lf 1958091) (lf 125353251864630)) (node (node (lf 4228079631) (lf 15234940950) (lf 4228079631) (lf 4228079631)) (node (lf 101553901283135817486237712) (lf 7305793446681575456800) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 958549) (lf 1144040757645852679)) (node (node (lf 15973466254) (lf 5903633720499123699724) (lf 15973466254) (lf 15973466254)) (node (lf 136903762043081) (lf 972891875030270032) (lf 136903762043081) (lf 136903762043081)) (lf 3416479) (lf 139646433132598))) (node (node (node (lf 909811796654784651) (lf 9150621000632472748108) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 17114325179) (lf 5903633724897170210836) (lf 17114325179) (lf 17114325179)) (lf 135805324288199) (lf 3457387)) (node (node (lf 12416393367) (lf 9371981940512506298464) (lf 12416393367) (lf 12416393367)) (node (lf 1679563) (lf 104463671476246) (lf 1679563) (lf 1679563)) (lf 1957999) (lf 963872583899070522)) (node (node (lf 2617548835) (lf 1022425977802244128) (lf 2617548835) (lf 2617548835)) (node (lf 5839167571) (lf 120957285662756) (lf 5839167571) (lf 5839167571)) (lf 8523800631) (lf 918833285667848244)) (node (node (lf 93091568025198314593337364) (lf 8117414146134136815628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14094516378) (lf 3490077) (lf 1144046255204073526)))) (node (node (node (node (lf 1597579) (lf 1026922976333430842) (lf 1597579) (lf 1597579)) (node (lf 93696104730988573316399126) (lf 6936651389728249266190) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1843297) (lf 3277113)) (node (node (lf 10805715087) (lf 1144037459110920270) (lf 10805715087) (lf 10805715087)) (node (lf 97926681079912863791333380) (lf 9932505108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108608659625) (lf 3473789)) (node (node (lf 6241345557) (lf 1022435872064864268) (lf 6241345557) (lf 6241345557)) (node (lf 121510062301325) (lf 828747000140202010) (lf 121510062301325) (lf 121510062301325)) (lf 1085498367919587536) (lf 117656804573268)) (node (node (lf 3288670247) (lf 1022431477910601798) (lf 3288670247) (lf 3288670247)) (node (lf 48934106488855) (lf 118759872987196) (lf 48934106488855) (lf 48934106488855)) (lf 136905641238745) (lf 9150666023434607001652))) (node (node (node (lf 581639) (lf 8855464078357723643962) (lf 581639) (lf 581639)) (node (lf 11584834534455804051482) (lf 8117288046444081840142) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 123709823844512) (lf 3440973)) (node (node (lf 7748434236364146507923) (lf 1035951066443415636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 963880284776317062) (lf 118757188632596) (lf 963880284776317062) (lf 963880284776317062)) (lf 909421) (lf 1026919677798285319)) (node (node (lf 2214813711) (lf 1022431474555158548) (lf 2214813711) (lf 2214813711)) (node (lf 1712209) (lf 990876586725834778) (lf 1712209) (lf 1712209)) (lf 2023635) (lf 1080981567373705302)) (node (node (lf 15906152589) (lf 15571116136) (lf 15906152589) (lf 15906152589)) (node (lf 1108003719927611542) (lf 8560262135479863541828) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2089087) (lf 1144026463994478646))) (node (node (node (lf 1646737) (lf 1035940071327039564) (lf 1646737) (lf 1646737)) (node (lf 12685107381) (lf 891790797853736974) (lf 12685107381) (lf 12685107381)) (lf 134705812644005) (lf 3490145)) (node (node (lf 117657878806662) (lf 9371954913417183887446) (lf 117657878806662) (lf 117657878806662)) (node (lf 14027399367) (lf 720658410059857942) (lf 14027399367) (lf 14027399367)) (lf 7584194661) (lf 131948911968263)) (node (node (lf 6375530511) (lf 1022420479841370138) (lf 6375530511) (lf 6375530511)) (node (lf 132506252353741) (lf 7674737335355692335136) (lf 132506252353741) (lf 132506252353741)) (lf 7852433461) (lf 1144050653720461432)) (node (node (lf 3691421747) (lf 693631314737446924) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454570696) (lf 120960238452816) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3211529) (lf 1080981565829988406))) (node (node (node (lf 918813498284261508) (lf 9372062994310682837068) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12685090977) (lf 7305586274501646270484) (lf 12685090977) (lf 12685090977)) (lf 135805189808295) (lf 3482023)) (node (node (lf 14563877013) (lf 8855473108646722584676) (lf 14563877013) (lf 14563877013)) (node (lf 1679437) (lf 936831192174034966) (lf 1679437) (lf 1679437)) (lf 8523735143) (lf 1080966174210916410)) (node (node (lf 12013838499) (lf 124805307940896) (lf 12013838499) (lf 12013838499)) (node (lf 14430134419) (lf 12751192112) (lf 14430134419) (lf 14430134419)) (lf 17114800375) (lf 1008905279020630068)) (node (node (lf 134702859493557) (lf 855760901323079692) (lf 134702859493557) (lf 134702859493557)) (lf 6510321741) (lf 3440927) (lf 7896125300132025040954)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144016568389894202) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11511025036863824265240) (lf 675618015739559950) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 53332689952801) (lf 3440955)) (node (node (lf 14027071633) (lf 1117019159478976590) (lf 14027071633) (lf 14027071633)) (node (lf 918844288368394372) (lf 7010609506107596963860) (lf 918844288368394372) (lf 918844288368394372)) (lf 136904835915977) (lf 3383707)) (node (node (lf 2214764557) (lf 1022399588314824718) (lf 2214764557) (lf 2214764557)) (node (lf 8707854109071898132676) (lf 7969849208440028119066) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974965) (lf 125353386082388)) (node (node (lf 3825541157) (lf 15235334214) (lf 3825541157) (lf 3825541157)) (node (lf 103367511432038939215052822) (lf 891817186132803646) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1121531563521933528) (lf 102260219002934))) (node (node (node (lf 1630343) (lf 9150620990736868098106) (lf 1630343) (lf 1630343)) (node (lf 105016045559963) (lf 91268994875406) (lf 105016045559963) (lf 105016045559963)) (lf 843875) (lf 3244369)) (node (node (lf 83418980840614172431630340) (lf 1035953265466703956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1035945575395639430) (lf 5903651740395191353366) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 909387) (lf 1116991671687872519)) (node (node (lf 4228128791) (lf 1044959918052671508) (lf 4228128791) (lf 4228128791)) (node (lf 53331750412361) (lf 10737811488) (lf 53331750412361) (lf 53331750412361)) (lf 1728691) (lf 1117015861816655968)) (node (node (lf 15839035532) (lf 5903624713299868942348) (lf 15839035532) (lf 15839035532)) (node (lf 66526963769431) (lf 127556503011396) (lf 66526963769431) (lf 66526963769431)) (lf 1720444884026638398) (lf 125351037091894))) (node (node (node (lf 7379454317793767374980) (lf 8855401037858544992332) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1564735) (lf 114358739402766) (lf 1564735) (lf 1564735)) (lf 9003074085041039229092) (lf 3424613)) (node (node (lf 5972893719) (lf 9372026971011221946454) (lf 5972893719) (lf 5972893719)) (node (lf 14564270277) (lf 101165136543766) (lf 14564270277) (lf 14564270277)) (lf 7315693645) (lf 139646903238710)) (node (node (lf 10551960982613844508694) (lf 1022438072027676698) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 132506252353681) (lf 936836689732173856) (lf 132506252353681) (lf 132506252353681)) (lf 136355885383860) (lf 1080962874132054068)) (node (node (lf 12148170915) (lf 7010483400919983849484) (lf 12148170915) (lf 12148170915)) (node (lf 9150593986187843141784) (lf 14496284760) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3326217) (lf 1117015860944044086))) (node (node (node (lf 1187857) (lf 126450682986574) (lf 1187857) (lf 1187857)) (node (lf 12617973920) (lf 5903651739295679725588) (lf 12617973920) (lf 12617973920)) (lf 9076870067985174806694) (lf 3506547)) (node (node (lf 1269787) (lf 9372063007504822370404) (lf 1269787) (lf 1269787)) (node (lf 51132727140365) (lf 990874387702579222) (lf 51132727140365) (lf 51132727140365)) (lf 17114734831) (lf 112159246368844)) (node (node (lf 11342749859) (lf 124805710217254) (lf 11342749859) (lf 11342749859)) (node (lf 51133264076869) (lf 770096) (lf 51133264076869) (lf 51133264076869)) (lf 17114783959) (lf 8265105214304626065460)) (node (node (lf 103915996881045) (lf 114358605185036) (lf 103915996881045) (lf 103915996881045)) (lf 761933) (lf 3227941) (lf 8855355991966666555450))))))
set_option maxRecDepth 524288 in
private def p19923 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc609406b807201aa146c4450519312601d8c4898e3141c6384c41807a310261ec03f187931ce01d8c7298af13ec62b4c31805630c25adc1ab16b5030601580c0832300f40c842bb807e0aea15fc03f057d0ae601f82b8856f00fc15b42bd807e0af2144c03f051101de0148076818f00ac06340c38056030a23fc44308fd306e0158c1a81a700ec06940d78076035a06ac03b01a901f601c807c818b00ac06240d180760342064c02b0191117e220845e88c31104230447d888611f223dc44308f511e62218478830f00b40c342a1805e0a8214fc02f053d0a9601782a4854700bc15142a7805e0a9a231c44108c5338e01c8ce29983138c6604cef89ce331a5f7c02f17dd33b61df8bde99d710041f34ce9882231fa2e6c4e10f69001e2e68006816f024c05b45d98aee170a0e9c0470bb21a0430381d299cf097413f40b7858632ea037c541016e13440378c5899cb13dc2344ce3813201aa670c099013a073460f81be99bf14bc29a859e80d701ac03e4cdd807200f40e6428b851600fc1d74bfd8ad61702554c447030e06fa22ec55917fa11722d4c57b076214c42d1428b8af60ebc1d8828b0571169e2d3852d0b5127d64fa8aa9023e2d22146c2d905be0a3265ac3d319692756085811f13a9325e4ef8a8b025a2d225d0ca4f17420cb45cf4b0996122b540a48a36885310a4348cc970d21336e2bb8c8499b314c41d185a299af153426e85ac99ab15dc2e24b6d96da2a9c0f68b8099a7044c4a84cd19526333e4f381131619333624c8ccb89fa145231ec6770c793326115825d0405171627f85c4998f00a401681be998b15ec1e5859e9987140428a4cc188821564251845c8cc319dc3304cbf89ee119a65ec6810bb2011a65dc351194f329c02345fd808e17f40be4cb98cbe1a2434a4cb781de017a2f3c68b0bcd32d61ea805e8cf71a4c33d852a99670e5c38645e18d1a1782658c3d5195f0d7c02f46138d12184a656c5550cfb1a2433e852a99570b8c2cf4ca9813e017a2fec5fd0bad176e02385db0c95329e2ec86810c7d17fe34085fe8e971d243a5805e994b026402f4ca38a02073a650c0dd01d20e722e5c3eb07d2133c2e54c9587f23252176c1e503c60bb264fc57d0a06171210bc575042d192634486488c47189c31146698cee19a2625c26318953276293823499370d9c34745cb8a6e172a64ccc5909a5325e3498652992b058c213463b8d3e18ea649c56b09ee16e2648c4d10a760fb210bc0cd042d323e1568466991b099c5d54c6385c2017a5f4c24917d2078c6314c8b8bb6011a30ac6810c2918663278618991311cc2584c8789e616e2337c5010a31131633784c4990b13fc2e14c83819a2c0a640c57f0b8531fe1568bcc98bb14fc0f181e518ba0fba3bec54f0ef9173e2e7869098fb09a41234c11820e0bd46088107049131ee02b805b02d931e627d85be8caf13fc2e445d18ba2195a63bc5070b9531d62a785aa98e702b406b43db87760e721ebc3d700b60f6a638c26b0b9131be2bf83b584d6171a1d7c3b50a6e0eba636c5ab0d3a31ae2b584f70b7531a634e85aa98cf13842dac54f0b69319613785c497e311042998bf1183e06ac22f4c6383ca318617a8c5c98bf01b40828c5d85e6007a176c2f105da007a62dc48308d1199e33386a298b31114223801e98af15b420785b898ab1a5c31cc6770c71314e28786910d2619ca628c4ed09a5313e5a68aad023e27e2621c44109d6134a34ecc430d39313612c82448ccf1a243334c4b83b608d2624c0f101a1311e1ba83e6988b0dd41db4c438d3e1a3a620c505032130fe2828c1e8447088c02386170bb719c42ed4c3d85060ae2105c02d034e05d40c34203840614cc1054c3b86ea0fa2054c0ab0152150261cc1dd048930de015855b019130a629c853f07592d5e16282cf16ad2d6e23982db18512d4e0d381bc969f2d3c5ad82c116a52d3e16382cd169d30a601e8c28986b00f40d4805e8183029c0604c338342087a618c0a701ea0302617c077185b13b4615c2ef09a530a60c8801d0575309e01f82db00bd30965b5850b16c1308e03b84ed0379308611f81088bfb1a342fe4c1f834e00f40ba81908c5b1a2c3164c1d8aee186a1aac35500bd186e283826d0b8908be116822f00bd174e2b782670b81130e60e85b30d1e174c30d8679046a130c2954c1d897212ec29582350cfa1a2430f4c1b814a031a60cc05307b1305e2bd83cf075930561ba83ef18270bcc15c43678d3e186a1b0c36100ae0d9a608c53f07dd12b625683ee981f0ce42134c0d84b2091a605c1dd04113026220845c980b08ac1034bfd85be167a5fdcbed0ca123de47b890297f303340af4bf784ca094c60248f7881a2fe447b868f0ba61a745fd48f787f223dc2d7854f118d23de5fe854d11ee13ac5fb4bfd87f216ac26a84dd17ee23da5fdc5bd0ade1fa230ecbfd0ba61a3c5fd861d0b9e1a84603c5bd0b7e147c25b85ac97f708dc2918bfa980b103408083f917fa174c34785af0a3e148c2de8c03846e30063508bff8d2618725fec61b0d3a08dc29385bc97f708e425d85ac97f3099c3f44bf7849a09543c9818503792fd60b1842497e70dd41f74bf183c606425f7c28305aa15641514bed8d3e1a725f5c56f04ce16f25f4c3ed0a7e0922256c37906f6007a144c289057d12ae255805d0959) (ReplayFast.packedGroup 6 0xafc2d14165857a12443f787dd02ce33d423281650f81059e3ee8cf5057a12443f787c11a360fc43e5816306661f5c0f381670fd90cce2a7856d07760a6e19a842483cf0af42bc87dd19ea3454177816316d21f0424887ef08861b6436a8375066615041f7849509d2302422f80b30b420a6c0f9817704ee079c608801e8c4f095c61c44918afa140c2e1439b84d2091219fc22b0b410cf6313863e866b194c32885cf17da16ac25b85b882cb1f2c2a184fb0da61b5c1fa83350fda158c2dc86a30d421a9c32785cf0ba216ac26e8164866b0fd42a185330ab615643af87e309ba16ac347869917da17bc2df825f04ca1e9c122824b049a03fc0b180bd02650aae2e785450fc613740d2c3fd0b5501ee224854508ca1b4c36b83bd06de16242c6839b058e32840d282ab092219ac31486030bba01ec19f87b505d60cf419a433f88920bdc14b83fd070d059e27d85630b721a9c2e886a10b9e1a8c32784650a8a059c3f184dd19fd059e36986d708921f2c0b2c54507820fd42c48425084616340b28167067e06942ee862909210cce15e857906661f2a31bc69d0b590cce3f184fb08860ccc3da863585de141462841f1817a07c2199c4df06720bac1f9855305260c0c31b86350c9a18ec226833309020aa4617c50508f10e3605e8255071a16cc60bc6450d312fc62d68c9b046d1fa60d584b488bb04d457742bf815e33b215eccf9057a016c3e082bf082210543eb87ef06ea0f24640857f099e30ba15fc7c1057a016c3f4845d0fae0ab45e682d9057e0b545ef801b177a030c3e58b8f87062aea22eccf9057a016c3f48cf706ea0f2422e87ef0fda2fc464986a10b9e15142e683e70866132c16e82d705ca3024296837688bb33e415e83c906ea15ec6588c170f96132c17782d705b60b543da843b0b4e167c22e855b0fc61d7c149827704aa2e3a68ec2550b65346e1fc8be299f31f7467a82bd00b6015c0b68c7e9963016c2bd83cf06ea30be1d88cbf07dd275633f85890c8e1a0a14ec4e9053a302215ec2bd13aa33943f749d5857a33dc4ea45a98b9e1a1215ec7e919621fb42b28c2f0b52086415e8cf70fde324c35186a10c9e173c2a2858d07720dd42e683e7086e10cc1778cf8996330bc6588c1d0fde1fa464986a10b9e1f2c68cc54f0b9a345e1fe8be29963275461785a9079632c267ec0ad19db03bc0684cb18af60a2c0778cb0985f16a43ee8cf519fa1fb461787ef19ee1f5c67683bf01fa2f7a67ec7dd19ea0af43ee8cf50b521fa467b87ef19261a842e78cfc9a2b1ed43ee87c106c20ce45ec4d13866e0cca688c1b1095d30be3f48c930d46193c2b582190fda1514617858c9a1f151c242858a99fb08ac3af855119fa1ed41fc822b0ebe15442d785ab09aa093436c86d5045e01d40e04d0d8c121772685c1e7002a0422683cb691576042c59d4c21890a2fd626f8c208b532fd42d480591a0e0af461183cd0fda12cc34fc69f17cd341e3e08053082210543eb87ef06ea0f342bf8c810762133c07683e7087610041b24bf58fba33d45fa82bc98ff058c5b445e7819e179c2ea4bf58fd216a461187ed19ee1f743f787cb19ea324c35385d107822fd2611c57b00b20f442d38c230b4516a668087ef0b521f5c20982bc8b5331fc68087ef0b5233946834d09817a1d7a683c7ed1a021fbc3f48c930d42173c2a283750b9a2f8c1f382ef07fe1ed22e6c3f1080217342d545a98b5231fa682c06900f9340e056810899f3027c1b245a98af616a2658c37701a202b433c4c7f8fba33d465887dd19ea1fa415e8cf70fde33e464942bd8f821fa43eb82bd18fd33e635086a70b9e174467c4d0184da172628385c899ff0fe42d54cfd87ee33ee27085aa99f315ec3e58cf50a9e0fd42d585af09ba09343f185590b460ee4212816104fd33de2bf861a99eb102c3e04bf18fda1fa43f184ab17e108e664d823899631f7465887ec99db1f743f687d707be33b2679c09f02d933c651d813f144116a61e583770b520ae400d80d099cb10543e04cd9876232fe05680d097eb0fd45fa4cb18f960f841e08bde991f15241e08588985f0f043e54377875e0eb41bb80d0984715642574c218526113260ac4dd0b652fc62428be693ab27543eb4aa9877e16224eac4110f811a7e5c5858717bd1a4e14182ba8d1b0ef42c440b7806e02da345c44115511a261ae8cb08d0f00a461746818052308a22ec44108b919fe2b88c8e8cf300fc60a4677887e339233ac53719b119c609189d48cdb10fc65f41c389ce070a331c03d17e119760328c2088d710fc235444d887a1132233c43f08cd05f6012817c852f009c14b4295804e0a5214cc0270531033e01980ce817f008c05f42b1806e0ac2157c037055d11a621f84688cb31a4c32e45df8d3e177a323c69f0cc518c634f86468be71a7c2f9462b8ce218aa300c6710c01189e34086308bf7189c2fd45f18c4e17c2322c6590c8917e632c85f88bdf19642f744c58cee131232fc6770ce9193e34486868c1b1a2430646438d12190a326c6890cbd1896312864c8c83189432046338c4a18ca314c64f0cd9182632786088c071a3431441b38d1606ca003c68b000d14ae33f852a8bbf19e429541b38c0606ca023c5df008d17762ee80468baf175c02345d58baa011a62dc4f1087e316a227c43d089d114621e84509827)) (q (ReplayFast.packedGroup 6 0x12ba0d3c4f30ac616ea077c55d08bd000601980011441034e2ed83c6817f0cf41a640438bba18646194041898e073a002c2d907b90006077803714b2034c1d28a6305660804509800114a62fbc14183a90aba11541d58a6a8003080450982b3006e296406983a514c629a41c880ef006a28fc1c186ab00021acc00282990892082c51e844b03da29ac521859908a5001601d841d083628ec52f80ed013e017c61a81a7148607b451e400187060e4400280010082010c0f480bf0bc617943158625052a0f1c17b83f7082e100c5334201856600dc52c80d3074a298c0778035147e306c10081fd0ab6157451e8a430752294c22d8a6b0356322222dc58708961d1a1d4c28305450ace01b8a5901a60e945318a69072203bc01a8a3f00ba0acc16d82d705aa307c0c88a6b14be294c51e80190836112c14c83831426306c6b4855d08761cf214cc0050082010c1e382990c56192a069c0d300b60352069c0d314c600dc52c8035147e2d6c53580d701de00dc52c801b0032029415d8a1307520eac2ae82a314a60e0c393871d0b0e112c52181fb14790eae0778035147e114c52185870e4e1afc1c181ed14a628f422d82a2875300dc52c8035147e11d4296855b17de15646d28a53147a0e0c225871c81a700dc52c8035147e2d6c53580ef01e20b6406983dd014a156c5f7859b0ab2284c5298a43041628f40f6844b0d6d03be01a8a3f006e296449380ef01e20e9416c80d3003635c423b82ba82f335c406840ef806a28fc01b8a59124e03bc1d483ab0a8235c40bc8693032201640684693806e29645348927075635c45318035147e11cc6d3849114d61a4c2c38ced14851a4e3ac84150e2503be01a8a3f006e29640778477124e11866b880d681df298c01a8a3f006e29643498a5301de307c5ad8a3d08c229ac225871d0e660ef43a340ef96b636b407785a69b5b034c5ad80190b4e36ae0d481909b53029407580d29b4f11cc23b859e9b4b061c10581af08f5368e0f182449b43118c0d78c089b03151c6c047c1813e1f025fdc3c10ac62fec2124d9f85de10041f54c5d8a7e31726cec26b0cad366e117805f0952169a6ccc56f0b75365e20a85b89afb35f43414c6589fe319228ec6370b71146e28e84c70a3519fe21f867e9b2b03b40694d938b5616a42c44d918afe171a4eac4f5087e12244ea4d8f81de03526c6c6970cbe14322bbc26b0aed31761f782f518b9362e1ba83ac9b13099c2dd4bbd89d607025c7cbbd171e2f7a6c3c5bb098208d26c2c4ff1901360e342858a98170f2c2d14bf984ce2fe2102c1051816081407a80c28ce7061427581bc8cb319643394d81891611326bfcbed0b7535f65f685b89af7154412885ac97f72fec2dc4d7986ea150222fc4eb08bd31d61fa8c7491ef23dc4754d779aee3122663c4a9198e017a6bbc0af016235d62cb85910a8135ce0548d689ae302c405785409adf00642e64d6d814602fa68dc4c7099e0c8a194c4af1a3612d2190c32909960c826b5c31d061a134a6b4c0f30185114e07781a904610c4622983110541359e2ce8d571acb138c2584d63885614626b0c42117bd357e18b836a9abb02741b44d5b87322bf26acc50b17cd0a5e24182969aaf16742594d55815a3122629c4d918a5354e0668d2b15f90c6626581bc86130c2418c84d29aa311641514d4f816615026a6c0a70185352e03280769a93018c04a807c980316ec60082349a8f027403b4c5398a616aa6a2c54f07ea16ba631c02f18c5350e1ba83b09a8312dc2dd4d3f83b6130a69ec2cf134934ee2d485ae871b15441c6466d8ad631ac333866c9a7314e429f83b08d270b543494d378c9e1a8a69ac5bf17f6109a699c4810b4d34c6133807a9a5f03dc0644d2d81f60f6402b816c83cb07941244d2b81da03520f7c60d03dd18c605e81ee87b70eec31883da9a5315142d7439d86de0e72693c4df08a1194605680d28c63109431886509a4b075c1094d23897608ea690c25319ad185625d85b288a30a4c228460784821502112c6070c2a089268fc5ab0d3a16f267cc3cb19f134762c085408aef15dc2e34d1b8af211fa68cc57911b13456134862699ff09a413d4cf98af6236267ac5511a3933ae27d85d2873b03341de839c9933076c64c48d98ab608ac2d145738ae615d446c445f830a117a672c261108932c612a85510b5d329e2a2854f1199177e2ef868e842f076c10b4ca180ba01641f043db86de0f6a64cc1d70ed530162ad8c0495f7076c11b47d781e203523e0c09b06451e9e12a82530ed51b660668aec8daf015402c816c8da7041c0828c988cd7015c150464d820208da31dc1dd040d18a657d813d14c1173607680d0869f061419ac4eb08c50cce27482a2857f0dbc1c342bd83ba1502155cca7069d059626e854d0b5501ee15e84910fde339403d8165057a12443f787cb0a62079c3da84e10a8614cc1fd85ab0d1e2fb415587ed0ac616f412f8265189a1e9a155c7b50ab2156c3f1875f052602f45de8abb054e016c61b407b857a12443f78ce500f61f2a0b3c181037901ee0b387ed057a05943e0854509221fbc2b184fb0b721a9435186a10c7a190c324864f0b9e17345f183fb0f6a079c1ba87d700f60aaa0b3c7cb057a110c0b2857902ce1f5c24887ef0f82315c35085cf1a31079e1778cea82cf0dd41e585410762) (ReplayFast.packedGroup 6 0x20b271ec507185938ee5b38ab9023e280a71ccb9b1492055c5724b49949a2ba409e8b489c6f05944154ad39bb20b9c5694e358b120dfc2264e33892603ba630c4d10a81130e0ed854f0985077e0ef8c6089870dbc2614e31879615ec6a14e2f85263712716c0bd0d8111e62bc84789c57038c1c54e298a6614e42d24e2782922992261c575098538962c4837d0cfd388e01e803f08fd34fe2b48d3e88d313c4244856508d138863308e169c3f15fc6c54e1d89d230223b4c83501de1da22b8c4890aca162a21fc43f0ae11ace02986b2815302a40634e1b8676371270ccd4f02111a362a4868c9c0f15247034e17852619fa346c5670d1930ae02d8ad380b212d232cc4f50916135c149833b0cfe196428645718ae219f2185c2df053d0a1614284ed08820d3c0c2830a850b1104275834f050a2b4a5a1c02d005206ea00dc01700360422569c34f01de0b8414f4aa189ca30aa4f7caa113de047c5a14a3595a6055c51a4acf94622b3c0ab8b449c2b04ac0968b42816f0cac05b4ae3948e2b8c50bc145142d291e0a0813d148d273e4e7812b1c2729bc54881571419273e4f289bb02ae273a708c0f51a99383e0ee825b0491317662e82489c1b284c03b4285850a134a705c285054938262bc847a948b29145a1813d15c1325e142829e93eb27d464b8123024e270a703c567077a1632702cd0503910d661ac83e691f3122447c4e0383822d4c0e44e0183822d4c0e74dff9866302416d8da09bfb02f43cc4dfb985231241db4da19b4212cc60449d58a9227526fccc5d049503ae6c780d501d6081a6fbc50109ce14540de848102f6113e26e854d089d318629f81e118c20fba6fac2f5003d0de61bc82f307cd0d6629d84d286ab0d641aa4df389ce06f26f8c6371bdf1a3c2608ddc9bdb139c2694deb85b60ada6f4c5ad0d3a2faa6f3c37503cd18de31b85ba995f0d746574de583b2093c326478f89161e3a663c4a7198d31a626c8c689bbf13646ef48ad899222b215fc54f057d2f3e2b18bce97f3104c5fc439d8aea0e72611c05b18451a2e264868a9b3313cc6cc4ca9807632a26f1c3f9178936b61798dac9acf0b9c6b34d578362355a6e5c40d17d533fe12c8cfe9a1f1594687431185ca0c426c0c2db1b9528f60d68a3c88b30b8422c467f89ae360227cc4f90cfd33ae20a8cea8cef15ac33b43a981e63532000c03100010b5616a83a89bc30b7c2ed434f8aba0d3a609c2d7182530f616a8c3c98d331a46cc4dc983c237226efc6371b31376e6ed88bc8617314418581be9bbb0d9c11a4ddb8ade1f1a600c4b7097630026ecc2e707c1375e16780930ba937562c0847c8a2f139c28b4dd3813a0c5c6a54dd1898e06f26e7c57b076d01b603684d29b9b027c1b54dcb88da0ae26e4c1df003d371e2568105003d32a60768ca8857f0fec15f4dc585d60c0a6e1c5310a6e168a33ac3af0af619d41d64dc1888a110c29d8535075a36fe16b82b89b770fe41fe8dbb117a0fc45e282ef10f6105427d83eb01fe0f9c0b0837511522fe43e34dbd85de0faa6ddcbc507e20bbc6dbc3e70a6e186a5fccdb717f136e60ee8257180936de2fd86a90ba536d6276831e8bf3104c2fc433386660c926d9c0ed197d36c6222844100b60a8a353c0971a0917e65f58bf90bf21a9a6d7c52d0a72081a6d6c01700360de408483ec9b4f2e6c0978aba93ab15c41de89d4979f151428e4bc587fe0ff44294a6194c22f3c1968bc49b4b13f423c4d4f816a353a184c30900ed322e01382c91915357e07d83e09aa30b9c07d862e9a1b11c40c84cab85c20a8a644c2db057530de18d8076986b026c03b4c3385060b5414f4c198362017a5adc2d9056d2d4e031809500ed298e0d78c2694a701943404935814e24d251fca3f018507ee05480c283e707ec0f985409487014c02b83e0947f30dc0544a3d83e6061a509c06709a5116622c82a093630b846a849ab89ce14624c4c0f10ca118be014809b00bd0a561608281055e0a54301862e9307016402d8473096525fe16d8473182525b601a89578bba186410f494d80ae0154151801d030d24d607b80c29267015c60c4929830e06f245fc95d0842256a437c08312451e3e24488be8f1b120c437478b8882110c3c5878f09121e32456c443088e22b2489c0f707c123ae049808512451e5607580a501851c4e389879491932324090810f12552326499810b12ad22ae044809112291cf618d82a48d7f1afc489811f12651afe09088aa8bc714d429d83ad125a25c44b789730bc61cf44bb41f983f21afa456cb53032122ae09289088337066c4c481971305066e0d1819b12fd1d6649c8421126d1d1e49a839712511cf6195839310f11cce07980c88c4304cc2f786208e4f230c24188c88e3b029c063471389061e5a35fc441088e0cf235bc6b711c6122c47546b7890a122447246b3802601da355c441088622b424288aa8d2726dc4d785871319192e22084470c5706bc0c34625835e06fa2f2c995070626ba2f1c96d070625ca2edc441088a0a8a23bc9af134e10844bd4475861e0b74150445f81ea032214cc9b102220a6222dc09d1abd114e68681d08897082c0e543f7813a0d8a1e3c5350a5e0b9465543ab882a221219ec1ad030d0ace4ce89ab072e253214cc9631362048c093893f1236029c0328c5884031104221805b00b2))) (q (q (ReplayFast.packedGroup 6 0x28f24b6c02512d93a0602a84b49cdf121447e4afb8cf62bea736c67b1af5399e26f8dde9ccb14b4642436385c60d8a72ec4e50a31394e29881e69aff016c6bf4e4b8a5a170a71bc113140138ce3478e2586ce37161298d7a847b098411e45498a92371270fc0ff0205381612e86729bbf0a4c6c14dd784a609841424dc584a6396c34783671af5360e19c8dc49aff014c1b24d7b83b609843264c2989ea0d0428641798afe15041db8c2901e205e269dcd3b0b1918d6221863494f3048453c4d6797fe37926a3c25303a934761298d1c9a8306c46b34d3f89ce133c17a81c11a8e26aa5d3c357174d349628081cc9a3b15a42a287da991b139c6614c6b89f6103c2e04c5986ce37923edc1db04c630042d687db105531361318e649897132c2678514978b2d4c0e64ba789ca19ba4eac2f500ed23a608c89e691c72d0c27385010cde330c0de8cdd035e32ba0c5c5810761001e003826d031508e61298e5b020208e20c5c00704d2062a46ac2530c6d062e0c587a1000e097c73648d384363492448ce4b19010dce3278549087a0dca415cc010c6d1f6e34784c106ce312a3c1cd411c3d19f623683b68b5f02e4101418b800e09a4003826d0315092e2a4824a88cf208420888088317062c003825f0a9238dc41943739c4a19f2142c10117e108d622184668317062c11a8569000e097c2a482850d42173c27183fd1cfa16bc472824d04aa0dcc396ce0f030a157410244e38d42173c1acc3fd02c908d6003818b0ad2097c2a48235050b1cb42dd42358d42173c1fe8e5c8317001c13482350b6e001c280825f0ad215245e283590d1e2fb42dd84fb18d6062c142889086b333ec2d782530ff10a16003825f1cda138c415418b978a05943478bed0b6e001c12f8e6d031508d6003826906b215a4003825f0a921f6c11a8501050a35ec3c1844118590a160ed8501050a238c1fe8253180231b23edc82b0f7b110472243598ad2001c12f854906b20fc411a84dd02ca31b4347882d17da0d9c0ed82531b0d0d66177850109ca0d623c2c0af01ad19ee64d85b28bbf13f427144bd8cf612e425e8d7f0b5507562798dde800f177c0ea87e10ac6075400385490c4e1d6c1fe82550b5e1a3c5f68d970f791cbe28381ce8cc713642d541d583aa177e00384c3989a14e41da420583ba0812234c43d0bbe0592125c21b03ae095431841d588d2130c125800703aa096422082ef09d2134c2828c7d0736198c67f81c9012e38120f7c1ef19e9075623484c3000e09640ea472d89e613ec4494373831a1e120eac1d504972f142018c8c83ab001c1cd81d518fa1c7412583728c2b03e40b6437384ce0dcc05e8aac898715243c483fd0436075c65880bd04aa07be0f7869484971394177850119ba072c7218447088614f40c8824b00a23162234c627000d119e1ba8d1c860f0cdc18343738f0a1e0c73781a686e30064084423589fa110c616418b8f4233ac4044007800e062c2a48371046a09843e885670cae1f742338e5a846b08d41b8826311ae152472d836f04c6076c2b485490d2a193c33e8e070d1a10f410d848111d203bc3c443719b22098411ac2650fc108766708e7e8317062c6c88657105e327c4ea418b8f42001c133883282070dd41f78e811875001e2c28e33031636441eb87db1b22076c2b4858507ae327c2a48ba7000e0ef473384e704ba13fc12685150efe0ff408184810436360a0c6c3fd1cf9062e7368e3282072ffc2e786150469001e0ed85690a920ff41298e5b098634fc34b86950d1e1cbc39688d511a60dcc1b886690cbe193c1b384d9091213c4234850f0a1a394c2c482370316063410e8103000e375a740c2ef080539961298e651cb539ee1fe8253098539b62a48e6d0fc2396c2b1868f17da16ec27d87bc9cdb152471bc1db04a6396c34783670c9938ce2a487a107fa38cc4168e371066364473d4e379cfa31ac6368bab105e1a8426e84030b9e20ac65885af0ece09341a781850636070a719c7a10ad20ff42a48c9f106639f44178e330d1e2fb42dd84fb101138ce1fe8cb11c6e38cc3b344e389c639b273fc2e506c5399e4c98e669cfb13cc6344e678a0237b418c8c1f03951f6e73387d088cf1a5c34a86690c9e119c64f87da88cf152424484f10d1a119c2c487d105520ee470f4e7b8b0a0f5c73388209c4b15242458e24984315246104d419aaa0eda33dc67b0cfa1a8434a8d409cf3158c6434e77888612ac4db4e7580ca30d2601c4fb0202099420a8c030b8139ce03681089ce304041328c030b7539be245843d0ac6152435286a30cc2193c712867c9cdb124c28a4e6b89d6082a734c3fd1961396e1fe8e5a9a8335042d54e67877a2e9a6fac3791bea0f9a732c68f17da0d9c6c34d9789f6365a731c4e7038137c60e08d49039d35ee132825103b230046f88d7a9cc308e42d74e5f8916238a021c1a1008539762d58e5b09b220ba72dc2530b5d39661778c469caf06ec27581869cab1a540b24e538a92381c2b888d29ca3025c03e4e4f957202f43c24cfb87f633ea726cc47099e3202725c4cf17e53926016802b04112f7655c8bdd07062eea700c4e71c010eae20983aa9c8f13cc26c86369aff35fc3474e458a0230b2721c50109a537b62808dec9c830b6c1d74e3f8a620eda62cc107020a316270cc06d1c312756410880913aa) (ReplayFast.packedGroup 6 0x14c411c82a71772161c5c181f703fa2e440958aae854f0ee4216838f023e2d52146c0030aba14c416a8e0b054a0a9c146852d0632237c6d288da84732eec16a8e0b054e2f2c1f68057065a341453341f3800607cc42e81c31a2a200c2a487b683e7140c7254003838614c40f98769081a001c0f38003047209941338d150f3508e600181c303e614c43b4840d000e079c20a8563042a150c1fe81650d1e2fb42dd84c1047234543f940038386085426e876903e6103420a856303d2150c14983fb19f61ea434b86950d1e198431c86430c9e2fb45fa8d27091a123c01287bf0ab616ec25f8305060602341a88cbb0c7e000c2ff817c8ab707cc20a82650ab51efe1e2858d01c60e3a3d9c24d19ad0afe1de829319f6305c15f421f8cfe087a3d4ce170f3f32e467d47698ed21e7a3d2c8151a3a1f1a3cfcd150f3e201420a81f28f3f070c10a84dd0ac6150c68e87b909f623523b4cd1504ca099c3cf467f891e067c22745bd8a5e13f455044e38782001a183ce3502c907ce0e1821509ba07cc2b18543060e0ff468f430783e6085427181c30ac60c1c2dc84fb0ab7099c68a879c863314c429683ac860f094c0e185630ab608520f9c2150386158c0f982530ab507ce0e182151a2a16f4126830703e6206a183c4dd1cf213cc24586a50d42198432f85cf0cfe113c2868165051e0bec0bd833707e21fd418c8db483e7345418388150b7a09340f945bd842a13742a18de90f3d156e66b868f17da09942de43079a2a0c1c5f586a10b9e156c10a4307842a0c1c35085cf0ab70fe40b243078386158c2de8d9704ca1e720e1c1c3060e2fdc18381c3081a070c183821507f205943478bed0ab62fac68a87a8860f1ecc2ad821509ba070c46887a50d2e18e41fa88a71bbe21dc18387688f4b1ecc2ad81c311a2085426e8c748a2f100418f41c38ed2070c183c52f1c89070e10a84dd0ed2156c2a187a5117621941fd829304ba1efc39385b309021a5c33086391a4e05ec0e18dd100e20c1c28b47bf8ab61e941298d1510611e9612e876903e707cc0b488e283e715742ad85310a5e14b42738b4304fe07cc11382290f4a3744657835d0a2a388c25845bf8b7e16f42608c9c8f6739943b447a589ce374428c46018c02185a3c7c25304c62bea3b4c78f0ed2156c3d247698f661da42ad878f119a150c6a387cc8a4f094c08086370a4e2fc23d9c7690ab61e3c13287a48f1f1e3c3b4855b0a621efc3d981e7081a22523e9c2630fbd1ece3df87690ab6150c3d9884d0fa6099468a88108fa70fec2798c690f851f261338e7c8f7f1da420a878f842a0d643b487b309e61a3c5f685b90ade16fc1328d150ab61ea226bc4d707f60a4c3c78cfa8f67156c45187bf0d1e2fb43d947bf86b208523d9c7690ab633ac3f647a59a2a20723c7cc551c351da632a855b11a2241c10a83fd02ca1a642e8876911ea229c205834119291da629881e70ab6234410a887705260fec48384d719f61a5c31c8e1b114d1c9e1fd8bf5197216ca10ac55b0aba08543f2855b042a157468a883903b6230c2a1865511fe15bc626429b8ade1f6a10ac55d042a1f2414d86558a5a186a14dc8c51a3a345440b42158f1e0a6c68a878f0ac615742a18531042a097c0f3872709c20fec68f84150f4908562ae86550a621da43c7880b0432381c3e985430ac616341dc85050a5a162c240847b03120ec406581e70e4e33ec34a861307f613842b187b3042a347c20a87be9017097413c47698f1e157434286830b9e2fb467d8727174e1da43d981a68f1f1954248878e8ffb0b6c0d784b48fc70bbc1f747d3904615243e9478f8aba1e3a369c6d3037a060462f429b8536001a211c4250846039404889568cab19543f1855d0f1e14b463b46558aba1f8c68a826d0ca91f8e2ae87e30ffa34542a1852f106a0ff463684d909c220dc72287fa8ffb1ff435085cf1c291ff62b185430b76130411c47e39a2a15743d9c26504ce1e8a3d2c80b0a921efa14dc40d02c60a6a3c7cd150ca91da641b85490fc51c9e3fd85490f6519563f385491075194e46088cd090a231a2d5c78f0e4d12de02d8059095e169a1cec7fd105a0e74205880c873b0e743fe882d096e21044068341107a13fc1ce8337135512de5c788190ffa20b414d883f0ed21a3c5f68e98873b1ff4416816310321ff441683f50a9e109c32a86530c92173c2d58769096e136441f883d17f6210427f8c81104a0e743d2429b87ea153c1e0856305352e3e3fe816310591ff660788250ffa104440647fd981e20945c787fd03ce0dec06b8c830f49303e7448b8f903233ec3478bed181e3a5c5c7880c9a0701a46814e9997d61e925c7c37505ee206467b8841082a365c2b08563107e0f2c7188cf9075a306c6198b8e9d2f206467d868f17da20944068c571a02210274ac4f3082615b42dc4c0f905a206467d86990ba20fec0b1882d101a102c6074e9380d2042263cc41518f130661728c189d2329a409e8b029d1f0e645e54e8d8ac616e23b4c3f518ea059426c8835107a128c65887689d171a7467d4e899bce1ff2743c2ef17e53a161f185409d070354068857b1ae139de07980c0978b14045e281c09cb7110473b4e158a9e396a228c55308a1355e08f8e1498d715b46354d278aa6349a67dc54f19f52fd62a98bf4947b0b9c6ab417782ee)) (q (ReplayFast.packedGroup 6 0x114424784c309eb104c20a888a8987130c277c8df08222292261c4c311e6102c45244e389ba156447e44c39bce21d426188cf00f6000c3cc82a70d2a183434b866104aa150c0eb824b0c6211ac10c83cb0b4e15642408bf511f9137e29c8dfa8987379c43a807b119e153c68a8799097f095415381d70d2a1834125863108d608642bd8c0a89630a4c1c6448f88a2211420a880e88a3123c4078411104e15fc1ba84911902133c5f9801b08a20ae402d82d919b1123e13584c3091e1044407448f9b22209a246c393072e2c0a234c48d08d209a4421448d88d611a442187510ea637e44668d150f2e1c7405e8aba88d7081420588a287e70fcc73344699a02241c5fb820488a315fc1ba8782840b081405442899a4633d2102c289080221cc2708ca707e2081442182530b661a3c1b38d7b0fd908161028d01120d081623488cd04b208143cb81e504aa02f41348a9e840b0a243a88753080221cc46687ed04b231742708003040a05ec0c288fb08a2196c5f68ceb114511a6680846b120d1126132810108d10a2614489070892345c466446b84ce1fb2234c2530c39112620a88a2851336dc45184cf0b863934248853711ba240414483e90fda0ab46398411019a2bca10bc261042d108e08f89ec878b04dc527435985ae0aea122c26d0489087e136827c815302a44188253078a087c43283ff0b621a3c1b38358843f087c28384ed043e38f413684410e5e09146a48df1037e097410543c589c2137426c886511ce1ef447843bd993638521c3cc6107dd0df634785b086b335ec3ef430788861104258421f91ea02a441887d3043e23d427d8894843f23d4183868f17da087c2dd435184c636621a6c4d90b590c662b78d86860f02a44188e1511750c160df83039a920732176c1b104610bae2b5851c83e3155c0f841e5818e1c740f240a99a2a1e1c12a87df0aa202a447882ed03aa0baa176c26705d731c447a40a98152239c22082eb11ea13fc6218c2d04b234fa175c0a911ce110444a87df1a2a1e1c67586a10b9e0a9c7228864854f0ffc2708cf4848b141c0e540a984b21f7c63888f50152219426f8d150f0e0ffc1538cf48153112468a87870e821cfc45d80bd048a14cc29c853d05da02a43ef8c5105d623d4632850311e223b4255825509062a92175c4ef0ade34543c3855509ba09541338636848b34543c388bb0aaa091413588f50fbe137412a83fd0b660a9e3478bed19d6225212dc25b0e590a46032801e82e7096c0b9421f8ade1f7a10acc01105637bc2d6420d89c623d41dd88e083ef11fc3fe847a82e7000c0ee8e4902e507ce2a4807a8007195400141738da6383a001c1730006085426e85430f9e345440f81db1bad070e1298284832b159c5544173842a0d6415381c302e615a410681c302e615a40ca84f500061f120cac1c30d2e197c0fb821509ba07cc614800702e615a40ca86950c9e1a340018de70fb107ce0e181730ad214940ca81f70d2a193c34686430d2e197c3308003042a07a42a1821f05d61b8426e850f0a1a024c227819d089a0a4401281fd197a18fc1a683c103e6163a175c3c51c56163a10fc00303860fd40038de7111d07ce26e850f0a1a024c227819d043e11320b9c195042a13740fb85430d2e19842268291089e070c34a864f0cbe000c0f48e350b12162c1be867f08d205cc0f982eb18a616241e284e30d1a0c0c6f38738843f322c30b821e8607143404980250bf90bae0f9830305d507ce0e186950c9e150c0fb858909c6065434682a7000607ca181c1c30a92000c27a8d1510250bae1538003041a13d43e2420d80061fba0f9cde711bd065610a84dd03ee150c34b8661089a0a4422786950c9e197c33481fd054e000c0e181e910ea07cc438856509e2316c687858906e6143c286820d032a0f14049896c854f07dc10a81fd042a137415381f70006070c2a181f310e21594175865b0d061a3c18342eb8c8e070c00182a703e621c42b2821509ba07dc2a182eb10c60ff40b286970d2a1984327844d1a1e16241dc837d063211a4154846b041a1eda175c4f9109d08ee080823a854f0a9c0fb81c3042a150c72984e3000e137463a83f50d2e1a5433086430c9e113c647858f02f6149410c85af07150a9e1538543042a07dc27284dd049a335c34b8661089a0a3c1ab82bf85de145a153c21509ba07dc2a1824d19ae1a5c330844d0522113c01286990ba21a54327852f0006070c0f4800709c60fd4647858f0aca15a433f8aa109fa1d3c450840b084507f63cf8bf483ef070c10a848b00060a9c0fe8875119e0fec26e8cfb0d2e18e44528ddf03ee001a153c1fd042a13740e1848500060a9c43888cb07f60afc4778c750d2e18e46ef88a0857f08540e1848500060a9c45082150386121400181fd054e21c40fb88ca854f13f4240828d89ce14520fec53103ce08540e18485000607f4477816303860854001848503fa232c26e828d11de138c1fa8c750d321744212840b11410a360e182150916000c24281fd1206139446582ef0a86379c1ab840111b60c7c1de836f051e0ff41c386431ca908e63f78549108907f60e182150916000c2de88cf0fde152468a884483ef0fec175821505260bdc26e81c302ca196415f86970d2a198431c864317ea30841828e2f09020a3410a81c317ea0a4c17b855d0a86) (q (ReplayFast.packedGroup 6 0x1b746f085350a760eb236ec44105a919fe4ca8c9108ea256c4ac832d0cfe176a102c3930836081233fc959132a37844ae85350a76015c02d867f075a25841c982048cff105c0b6466b899a13242894665932a0a84268853b07db120c18d83ec8ca314d429d853d0a5e0e1a1ccc399134d120e220844505490e66220844505ba19fa150c2a1073214ec4ca84d10cd60f9a1ccc4d10a760f9c4ca844308ea30f41cc82d985b2268c196899c873326546f08443187a14ec29a83ad089a0acc23a8205134e26d420d89ae840b265423a8de107e20812159c399056508162648205049a07021ccc39907260e544a2439993320e644a4444d81da1942102c4cd088213242218887111213742a685b30d2e19842268481090612142898cdf04090a8633289950a6a14ec2218977125a0a844b88c3d065e25bc6f0897308ee0eb41c9843b110919ae220844500ca0c6c3358c36852300ec05682908543110422282dd08ea0a844ba83130db91b8616e85da8dbb04b448646b7813e1a2607d816c8d0b026c0b644878882111465542ab8882110c44f889b0906121c1554665932a18de05386368cab134429d83e68c6f176c02d80c285b30cbc198899685770b6415d4601807600fc1d9458985c6244a2b2c3170805151e22084430d6d13c601c877486b3110c2228358895f025c0b64291888e11140148290860b0974325417d844218040be422384461324661866f060706ac2de42238a6a14bc37b8222850b1214241846884471d042d041d383a6097c32a89b7099a1d040e541d3850a074c181824d0dde14d429785a30b42110c3f586df0dc611043f384cd099213742a682230a3212a434487e1095e1edc18286650b9e1f3c1fa85b2895f14d429786ef0b4211043f3854d09ba120439387ce860b1204371835b0f8a331c27c83d10fb1088e22082850fce153426e81d30606093429a852f0dde16842d182e70902161422186dd0dc2132422287ef095e064c18284f104461f843e78cab0e4e0afc3db4223931626344bd89a7011e03941a4822289e3110c3f584f108821f9c26e8481066e363466b4305850a074c181827313250c0e29a852f0dde16842d182e70dc61104264844304fe03ec1818305095d0c0e26684c90a32027c66341d3850a133426481d30606145428c85bd060b06bc0de41d388860a143f584410fce1fc42428e5b132609cc14287f1099a1324284868d0a3216f40c98305049a11043f3854708861fac24286dd0dc21bbc4c5898d12f626bc04780e509ba335c34b8661089a0b2c0e94305849a110c14287eb0aca11043f38547090a0ee42c486850b9e335a181c4430fd611043f386370fe10a163a8830304d20c14126844104ba1db43c881db09ba153414247518caa1d423bac02b088e111403480a7003d1d4e11f8e92860b07a426684c90caa0c143a9476989b2137447e47538dde14d4297868d0b42396a3a8c4cd03961d044c843058c961d0418246558dde14d4264852f0902330c2d086548e9f316434747418886111c39fc1ab03211ce612a82530ed90c0e22184cd099206f40e08c1f06051bbe37789b70e721bbc26684c90882111c28a8655045a08ac49447398dee133413881ca8cab1954220844308d239bc481472d8e5a0b4c16889a08e5b34f44d644758882111423a46f78886111c6d546f187f20ff445e46e783ea117a2a9c5530dcd1bbe37784cd0886111c0d8819103951bbe37784c9045609c432581bc8dd3110422186e91a211bbe2218441095606c42de86e88da71b4c376c11f021a24aa374c4cd09921462373c4dd0e4d17962f289428da7334c496468d899a132428a46838a6a14bc2d1467f86260a8215dc443088a0e9415d4329835e114417383288cb725f44c681ed12851966220844300ae0154257465588861954245848312091956220844311f223fa323c50b131518fe19282a48c6f121472d461d85ce12ba30bca430bff0b8c1b4458f8b1e02a22fecdfd119d16f617283068b5f0b9421d458f800e22f22aec55d161a046c4f3455d8222049c4ec45558aaa2a4c09389cc8aab048c2aa455b85c632922aac12d13cd143e48e8943023e25ea286c4a70952017a25fc50d0de2143c6f384be89872f54532832d179112fe377850f0dda1434378840107fa130c01f86e917c63a3c25f44c3807e143437886e90856156c2ae86ef081e1bf42618555073a0ab45e5455d8a1a1bc46f3850e8ab71434378842b17c615561fe86ec8a1f1ba428786f70dce0124026833b06ca2f6401f80390a2f297c1988bc28a1f145c28786fc8a2f1b9c28b86e9082a00e401f86e90a4b2f645e6832d14d1145e28686f10dd210ac28786fd082a0ffc5f1450f807e1ba42618d85073a33a4377450d882e012c01f803b009a14341ba83b70af60f82286c417009601341ec446b8afe0dd4235450793fe2cc40898ab28a0713ec74644c38a0615f471144bf807e00e401d8af115ea0cb450e4479893211e2247c255069911460168a628497123c22884c30a0e092c286446b807600fc1db424b849601ec13384151bce2204425854f07fa1384235877503ba08d4636889c88d7153c25f424b80f6000c20a8775082a220420a8de7109609540eb8543082a0a9c34b86950cc21834125863108d608641e585591a662fd444c450d8986103420a88928a0f) (ReplayFast.packedGroup 6 0x1544247402f82262c52016c54f031900ae27e84788053075c1d6400b990e1a74331400986fe0ff41bf8009017a2d0c12e825906fe153c027800b0cc61a3c5f680090d5e0d4405e86ac801700241bf800b19de1692005c2a506e50026015837f005200b46778b4304ba06fc26a84ed0012002c39a83990e061aec1fe836f0961002e5a1825d049a0dcc16a837f0a9e013c1a686950d1e2fb41a886ad0d9e1b340ec836f087e135c3684009805a00ac1198029037e132c005800906ea04241f7402b8c6a00a40168cef168609640df86f509da1b9402784f306fe153c0158029005e0fec27086630d2e197c4e68aaf12820be417e84c50a2201840b881b3033a022c30281d087330dcc2438559073118d6015802d1529179e001833e89af135c31a86c489af0dfc26b86c68b4b02f435d42d5805a00bc16a4487805a00bc19a839886ff0dfc1b9802d005e0b5438d4483821a042c4e6437f86fe1ecc5a1437f8d1e2fb402786c90ade362402784fb0e110dce241804f06e60dfc3758d1d0d910dce1bf8373049a2d0a1b9c4830a8a00a4016837319de1bd40df834d09da13ac34b86e51c421bca1b9c04f090615142b18029005a34746778b430daa09740df834d0d5a13ac34b869503b21b3c33083728907013c392854f19de2d0c1bf8469049a1be41a6868f17da0d4436d4475839e31040e4443d8066179a210ca07177e0bf45ed43ad887a32b21ccccef0e890dfe12c8b4286b313642d8435382a2052456b42939472053450a404f809e307414942d58ab20cd2149c2d50e521b0405e802b005200b40178aaf037e13ac27682930e910b5602782a5805600b4664429385261c12027c04f1a020a92157c57f1a85014659a8e37156d013e63886df0eae1ca468a86c104360144027823100560abc7168a9a855f1b7c3ab87291a2a1b0410d8051009e08c4134802b001603447168a9902b229c2152c6df0e521d5c2a486fa85330ae41db420583b2155c1fd84e104a219ec11b41fb8826105438641f984b204220cdcd2f000607ea03fc7e30805018e03f81f900c619542178564810f009414785e480ff018c6a488eb1242021c4c24063923a066c045806312ce01fc073808b0102248403f892f022634144a941f980c625ea0cdc91d0116018c0cd81f90862259a0fcc08d134d066e29a853b076224740458063033607e414c8205130d0a66012828f09a21324193842f12f50816045806312ce009421782b3040a26ca0fcc91d010202344a3892303f2268a102c30106fe21420fcc07f029a34144ad419b923a02040468025088611141ac8c89128e248c4d089a513460e540a6895b09e224dc1c1848681cf03cc0b64091888611146df406f85020aba031c08f131500964ca8de1132a11042228cab004a0b5437b819a804b0b54037802500c603d46a6895d026a1e544a44063804a265414c8441088a24e4152831b075a245a012c025132a11042228063054a265414c847500de108418d83ad1229018e037802508420b544ca829908ea110422287590e7a03d4241810d122900964ca8441088a08144ca829908ea01bc0318299132a11d439682d50b4a18dc048806f01ce08640fc8399004a24740238641021a11d41a980f51a9a25921a9c93706a6142c49743998cca26520fcc299132a110422283ad0e7a2472012c023004a00840fc890881231bdc1cc406380fe02444558063186d18de36e89948b4b169431b891a8b4b2654332829885ab265414c8441088a0b542d2873d123516964ca829905aa14d429785a500de11d42208445054a0c6c48b89151222161c210840101510b5616a863780de265408f810d127e18dc4b142d580de265416a811f021a24c431b895485ab0b5403785350a5e16944ca8299075a18fc49c85db00b63534086895c8c7f26542c380a90882111420082a4890724dc6a6895a85ab01bc4ca829908ea0b543ac83ad823e01ba16ac06f132a0a6423a85db00b6353408688be85332654370829885570d6c32c41f9921e07e44884299932a110422284c90532134431f4299932a120c2ed804d08820b541d6806f005e0a64155866b12be042c49d466b8222048c49542ab8a7614d414883b30556121c1fe89b2855719ac3a38123055519ae4d481231271121e29a852f0d56167c45844838906353464844839b6226521d6c48713290e6601b803513010aae155899a812302444374325800e1dda142c4430f1619ac142848b0f25081617b82a480df01bc4bd899509060c946f085350a76110422282a505aa0c6c1d6899f134e26bc4da832b04090c966f08927099a0c945a984871cba337c26683990c8e11a4349827504ee22b40e546478c8e26da192c4c909a20c92335c4430e261e2a2a3c5470151120e370899487db14d422084430a5e0d5c21884ab1a22168a192c32509050aae4d4839712950a860d581cc80df2654268853b054201bc1f682aa8ccb1104222873c85572544018853508821114297890d00421b4c08d8081023237844ba896b12e611d436e86e716ae25c44b782a5195625a42d2832d05ee25e40748587055501be1508995088211143328c911bc211d436e867f00de32ac33586ef131e046448e46ef8a6a14bc37385a30dc71a4c2348079936e191c4d3406f932a01e401785350a7614f429786e300de01342ed46e39a56))))) (q (q (q (ReplayFast.packedGroup 6 0xcc452d480594be05445ec47fd9596050459d47f196722ae40898a028c4b189402f475995c62d1a3a8c76d023e0cca3a3c7b30ea21d6428587468fdb04a455347eb825e2d1a3f2c25904ba342a2aac5551c75078e0f1801e8fa7019412081088e8f1d1c5b047298a162ed2088c7d30e522ae40888a848fc7142c53547df8216048458e470581b2038c56f47038f661bbc381810b0e091d5e04787568fa71ca4085812316711ca63948b0c8e131c243e98cce8fb7044c08a89f28fab13b40e047d38e12042c3e7c11f13b11f365828add0a162be23dfca5f1662052457c476197322ce408c8a028df31ecc37781350ec21be42858b0488bb11745868ad902962d323b6c9e9140e142c4ff445d88ba2c9c09f8aca88bb04e422e4333952e2af42858ab285ff1bbc3b683330272142c5d141f5800607d42d0429397ae2df42858be4826f0a4c09b82fe8f27142422184410c3a01e217fca2d027a2b2a09bc13705fd19c62aa86708e0b2a5c2858abc8df31be458a443f8e0a2d82065c793019610fc58446718ce22d9a381c6ef0e061eca3dec4a100bd1ece6128b3e8f172b540aa8a3686671e2c592813515d90bc619082df0642005c17883328f5701ac1f747a98992134418f43278992134419342bf85be0afa3d2c67b040d1e7e16f8c968f2f015c02983dc8f27032c56246718ce22a0408689c88f2303f411846ed951a04ac4f045b1824204944e344298e8a136421485b08da71b4c48686ed1212042c48544eb89d636823c5c139027e2b220ffc1ff037d1e1e26481c08f0736d403b477d899607023bac0551a09122e26381c089131dd4244848b137e04c454747758eea0494090812913911dd64f78123024e2702245c12f1aae278a244c9dd1aae2a2206dc48b091221a2041c0db01050d4e1a980a88043008c01380211389020e0418a6f01ba2a1a3b6c76d027204d456d476d962204fc56040db81c2036a3accb3f148204f456e46f9967e04d456e46358c6a29445a6813d15dd1b8637086f88e8b1d14054408381c6038406c8acc8103020c517808113b50c0618087588e8f297c09e8af881b7039406d8a708e8b122472f40898e8e1d1450440838112020c4de471b81ba29f2112c1a1044a037438d476196622d8409a8af88eb3282c53f813d14d9089611281d086270c4c22c4757810a022c4dd4751960a04f45354749828a04f453d4747827a050c53a42dd81320b723a2c13f141d1d06275855918111cf60208cc286a711a41a2834110990c06149835305ff04d409d8a1e85270bfc1a9829285ff288c55f815716150bee18082ff14060bec4fd42ff85fa0bfc5dd4301976a27fc1808bd68e6b1494197832b14b100be01789e88e5f12ac16d8c3d1b410b7616e836a8e5b2d9c09889e68e532d9c08b8a92871303e404f838886330d9c5f681db04c60c62004c03900110c6e18d8d4a8e4f35c46ca472581f60f621a9c13706a5032e0658b09026a04f4514471b81c6039453747139606083c5c5456d83b2076c3b0456b8ade15ac2b687d48e132a4c542813514f91c16598870382162aca310c03d0356017a11dc1630202188411d46fb8af2168a366c12b024a2a42211c42313be2d040958a8a8847108c09086cc8df335845ec46f793e22a8c08f8b448dcb099437246f5824a2762379ca6902aa2c0a377cb151662142c59e46e58dca1f82375c15302b22b2a372c26110651b7e2bd86de8dc3107c20e8bd28dbf39042cf46dd8816101c44743ab881a0eaa36dc0e301d22ad236ac4fb0b8231ac363856f0fa91b463d581d70ed91b3e67184d28847108c54f466582d605a4332850d0862146a332c16b02d21994286835d0a351a461af835d045e09f2213c4270d2216c2366ca8b024a270a2c6c21b0ad2163233bc481031219da143c2e1050e0a8a184ca1306110c3626584cf061a284c61a46c9888215642a046c789ee2ff2362c0e912ad09ae1358cd48d83128c07746bb93a628041cb89fc8d5f019408446679afe10d227cc4f90cce315a356c3cb0af6362a2e9c4130ba5156e12c826918fa0a943538cfe801300242ad450d80121432355c0091bf11a4e0048df486ab00241aa41df8012077a345c009195d19fe0048ca88cf700246e4466b8012371a332c0091b35197e004868a8cbb002465a465580122fa2320c00918bd12b600484ac8c7f0024613401f8012007a02fc00900bd18ee2a68c148c6f0f2c21944618a7614dc29884608c6b33c40aa814315b10dfe07d837e89bf14fc26f4631800e1e92302c4e717890fb617283ec80df0b0403745a5835634322afc26d0e5d155e001863a857b000c15e42078006081a290c0030abd14460198b0281d7000c07544d78722354a262c5570c610e361fe838c896312c45a68b6902b628ea258c4b1175a050c53444b1828e0514528448f84a63982243cbf900f511e65808a67027a2d9a21fc13714390f7e2808cdc876700fc01d83750af60eca1d6c03f00760dd46e7432d95e60cb457b4399807e00e45af8a39065a2d621c7c49d199508be004822e8713002460c437f98f60f7a1b9c0ad0cb90d3602b805509650be62a285510ef90b560118021137d066e07b819a854b073c0e48c3f1ba10826553811f13e506ce2768073037d067600181e1041106361c78521071105c6004803b196d018624d8512809f) (ReplayFast.packedGroup 6 0x7bc40d418d9b7605842a781f1031a02f408081b2844b351434c85ef017a387c09941f1905e351434c85d1049610920bdc0fd1a5e00dc126820102f61dec0f7c55105361f2a0bdc03701fa34bc100824d0a9e05ec0c6c29b0ebd05ee01b80fd07fa34bc100824d03b205ec13e8219031a1f7405e84c504c607bc30584bb1bb906360ec8d450d2a1834262417b84e2097c01b8d2f040215ec126822502f616842ac88e50e9e18ea0bdc3b9049a00dc697820104be089405e81d90b2e379430f86230c86183434d818d03e218ec147817b066a2392112c1d91a8a1a3c1b38e1f046d080640d882f0ed602f40b18a9283eb058c0808a7e81fb096401b857b108a040412e88cf0de209342fe879901fa05840d9c1d9026617b42f883670d360a2207ec1d9049a0ee40d980fd04fa08642cd84c503de183c26e864511fa06341478e1c81fb09c407e84e30b4106ce0ec88f30b3a09f407e84bb047503f612f874f19e9038623d8298811f03f44268341109d018e0a88a32806f0bfc01b853500c601e417181b30c8e1104221852f07e209341dc808f136e0384214828112f503864a781411369023e284807905c6116c6f0839105760d8417b883f131626dc4bd8943133e038404741b383ea244a031c509006e378429784c9088620c42c2820105ce19643108441099a0ca451e8103126a1a240df829100c6262c4c6865b044903f61a2884c806f0bfc07e803701f63764081857b0b2e100c1ba82ef0c0e1a24023801b03650a5e0ac815b144106ce27681b313621f0214acaad13f2044c593402f805e2a5a0fcc19f03f2052c0a78a2083f328b40aa8aca833f29445778149164d03f617f8509006e067c0fc80fd05ce290c6ec8ad31a960c6c0da805901e213a423184b30a5a14c433e8d6a81fb0bfc20181f9006e067c6ec80fd04fa08fc28482e700b212cc2c080f115a613a41ba82ef076e185c236832308aa386203ec07d026d07e601b819f1bb203c409a419f806e165c42180370af6165c0cf81f90483352409b41f980ca011a0cfc5250af600dc2cb819f0e1201a4023408185723112023cd4f021209046bc4037808e142401b8616808f02040fc8747008e1f4a0fcc081006e1e5452186890ea1039608986ee810300dc3c687cd14861a240a087b2808f02b403281f8806f0f4401b8cf301ca00dc023878d07a2020413987ce810302040a88cbf0ddd0a0613b85a081cb1f3401b80470f1a03940ab8a4081cb055c040c7e314bd011e1e884ae806f15ec1e782ff07220c9c1d280e5080607d428487b308b60bdc187804701022d3c16a8a9316d62cfc5b48b5d16aa28ec0d18331006e02ec14a40478f6614242ff4037806e175c02386030c660a02072c2ff080614241e782ff0746116c19383a50af607d41c882f7061e0ac40728297011e2dfc0a285ff14810a5e5f381450bfe29aa047c2c7011d039642580e4811f068c0478037004217542eb862d0c060a0414b42b1979a05142ff8a58852f27ec08f8aae85030a0414b82b087470c9c1e88cbf0fa50c9e28483a3064e1eca1d1c509110e0c9e2ff852483eb07d469742ff8a120bfc19380790cb2009414787a9136632446a589351b761552193c2ff004a0a3c28482e310820e8c3a383271b991066012828f1aba0c9c1b043a38a1226cc4bd8e5b0a8e10644da42ff85fe0e8c43982e71abd21ce17f88731112290c72c8d4a91130e8c17f8dd901ee044240ecd050a4b149440e487387460bfc6ec80f70aa91d1e04d86888e6b1e542aa45258e8e3a421d1c2ff148621cc3448525074639646a583e88a4b149439a8872910f1e340a087cc90e7149417f8a430d121db414981270f65149617f85090c2d0bfe29282ff0b2e210a292c52505fe167413e83d11b7605b404b86dd97562c040aa8a6685ff210414985250af636ec13e87b306ea166c115884b0a820bfc12086dc8fa71ecc377813b0f191496139857b06ea066c29285971aee21cc3e9855490e704dc6a485548a4b09cc42085248dbb353c68546d1881a1b722b6c56d0da121c606c8d6c90df03cc342486d8a6e066a293c2650a4d067e07b8a3e82fb067c0be41ef8aa207ba426c8970676219a420c3cf0a1221341b08d5d108121a611f827c90cb0974697484d879e14246ae883f0af6066c2aa484b8b36210a3e9c5411a9e1f4a421c3d11d050a565ae829516a921066f08326907f0b8c41ec09f06d118c62968e3e8b1f02a4318858e8bff02642ff4729977e1ca45bc406b80d60faa41cc2e70b220f7241acb011756052c59c478d97b235645bf40db81b61e320e5c4c70395189605086248ffb00543404135826a2c3456c814d16d104d63fe813502762c0a2aec55d16ce280c0868b388f1b1e34436483185ce20b66d084aa9017202c5e0482b845609fa402c09f086217fa3f6c80516611d1e0a2814114411cd66a487468a4b1ecc19981230525145e39a85170a491fae3f587ed15251fae09187ea904b299c580815717c5208e3b68333025a0a4a40ecad916d2055c51d47cf94822dfc0ad8b76841308245a347518ea21eca241ccd109061f3c542481995f22f640ab8a5e8eaf274c08f8a7c871b13641c640818eae0202408c811139e2b3a408c811024a04843a489b89023291c50b86f6901b049409089cc858f0b341638bae81cb03840728a9c9017)) (q (ReplayFast.packedGroup 6 0x24b22d8c5350a5e24d470885a28b3314bc29a85a304ee1e1a237c0ad0d5d0c6e007831a8833283409589ba8637012c06141f988de12aa0a1cd2b03f104e618d8143027228b2093c6bf121a25ac095892c824b049409343f7883216c42cc8a9282172d34556810b164d0c5e18b83f68baf146c6b285188bab290c344447188e212aa087c0a70d5d0436087810c8ac7026c30a42f988d207c42b182f91a75047e555811f169516562ca8bd28ba314046b1447b8e0a1c6a168c41b1709009e0118027155d04c660d871d1a5e032402d858a821f043c4748b0c821f043c37a412f88f61754098812f139904762e882d1023a04bc54245d593e604b455345d1963a2a9c08b8b988b6b374c10442859cb6196c14245b18fbe04545864209841220344f3812b152516660878a848b2b142c5f042d195722ce408a8b98841f0374107404180820b422c9caad13f204ac5c6458d858a0b2c5d74309813a0c222c5c375075e0ec42c086788a5b0ebc1d8858105710d862688360837306e4269452b8a5a14c41d842d185a206fa107c20f08790b5e16b880a865f0cbc094812314e50cbe53c8ae085af0cac1978a54859b026416b42c9859214ac5e882cd17610d1e1a3847306990b2616782c885a3073c61f81c885930b241688bb68a570b2c1698bb287a30f441e7805e8a1b127c3de45038b621bb20bac1750ff913a61a48452864b0c9405442d785ae0da2089ca9d1632044c4f544e38a023802262c7f5097f34743d744a384b2128c1238e751cc5118e1fc8462894b152c2c6400b8ac61514005429d8ab2129414e44b99a960a243cb843a896719c411f89f4805315d401444af8d32154467a84b90a55128e12c827a821b2d1c4f9810d163912863ca848288f7280c5cc812b1571063e0c784a11c1111b612e882a88c7140c34e8d28871f0e3c02f41a58a9e069222dc54f0a9a205a22ac25504a61d92225c5390b450e565cb8ae5072a2e6a040c54f010110a6464896a884b14044d54419954e2d1c0858b1c87e7094c26c85b4824f27cc0938b98878b165413e43c192ee24f408f8918877f0efc37b42b18fd60ac45cc43bf8d9a279409089ca87771bbc3d9810d0ed90e8e03f83e886e30104337436385c61c92072c33301ca1db21b0c4cb099e0bbc706434785b6260c310431f863e0d1a1adc05b00a60da21a3c851078221821a2c345068e2b9c0a48a4a868f052c0a78a1a864f0c9c1a3434f9886112a193c6e1064d0d1e3708b6486870d0c59a434186822cea1a2ca27163e05545614343972e045455b4341957604545cd42e185c218820cbc19708a50ce636580cd0e2d0cc6198813907890cc6591814314550ca62cc85930a810c9e5b4841b16c10c7e1df83bb10b50c6e5868a3b029e2d3209fcbad027e2c0a182c749142104f65278aeb027a2d2a180c1df040d0bfe1d588d70822225a021c0430f162d2217bc5510f910bae12982550ecd049e0938b46858f15146f442bb8dca20cc13387a0824b1cb4092812914050ac63f58b6702422ae20f8c1f108d108ee698823a851302746a5428180ae3a0211dcce500f508e641488b30fb2152447042258a9e15342a88778844709a4651420d91b214e460242018ac635f42c541f5841a22cc1df83bb11a107c611c88ce83df34742a488ce831b132c2678518830f151c72d417b9576281408f8b6881fb2cec5028113157502ee05d8a9113ca044c58540bb81762a0c08689ca8177047c08589d6808f2bfc7138b368087010c09f813d1499010e574814314390026021857b008e14bc05d85a10952088c26684c907a2146400481cc817716743464043806e010c119824b136a011a021c047099a320402383cf0bb6134426481d30176106418f804281770f3c023840304ba0eb407e8103088600dc47b81d30a5e15ec2d080bb0cb21a2207ec22d045e01d432f40bb8a761324297857b0b4209f4240830504be06fc1b983b7055219b2040c5510eed011e023808108063932040c04718de15ec1e78e870922006c6aa8080808f096412e80470af602ec201819b01fa0f441e7818681fb02ec1e884e7199a140466e81ee808f02ec0bd804704ba0f441268c8d09ca333425180fd0e321c2c38f872109f6102426e854d05d5011e12e80bb191a02ec0bd857b03360f442cb80fd007600e40068049097e1a240238bf70d6a02f4180417b84b209742bd80bb03360f441e7824d09ce33340bd8403030e063439581ef83de14320c3c4e70a3633cc1b183f700aa19c40df801b053e33040c38015802a0dc20c6c4e7199a06340f7c4e70a023384337418d894612a4240850d0e96154c383417b8176139c1e8818d0e5605ea0c6c3d10176139c0c68cc30af602ec0cd83d10b2e03f400680490e861b0c0238689017a07d20c6c4e70dfa05ee66180fd89ce128c286835b00ea26ac68d894d037d02ee12c80fd03de010e12e83cf006e0ee4697804302f6206a021c403049a0ff40f881611b9a09dc0c68e4f07fa153c201822515722df414d8bd717121af435c877101760d1c1a1804283e30ff420182010a9e2ae414d8d0883df100c01b824d0de2233c43a854f09c216cc34b863910ea233c479857b03360d844528d8307e60ce414788fd15620d3c2fe40fd84b2097407e418d83e2206a0bdcbf7117103f607e8037049a0ee40bd818d0ef6) (ReplayFast.packedGroup 6 0x21aa014c573044a16cc3c782d90d2a209c1b7802881ef089422d847b01ee10441834187830e10620e9c22509b216cc347836708f615b432681d288f715ac723445b89ea13ba1ddc3bb126a1d42225c025088310ac21241d383a6200a21dc425079e338c65140298ed6209c014883686af15a446942f785ee1eba063c0c708d10a162da83f6811308fc04441318036005a012c43b004a0a141ab837506ba1104098858a888300941f283ce850b10ec0128357050a31cc0efc3230a4904c63ca845a80b7071c22040258802016c21d8375004a04c40ef845a804b00940efcd7f08950096001837503be0fbc11a84cb099e304c01284a1075d11de0568cbf19da308a22dc48307de02744ea444b864632fc292405b8802016c21d432381323412142c2850269016e191836500b60354223c81d02690c26434827e81ef22cc46f87d9105238cc07b4025804a0c220dcc02503710ca60128328888b00947394443804a181a220c0250d9d10a60128726861b00941864423804a21b20cdc0250335107e0128d78883b00947414419804a3a120bcc02502f10fce0128e4287db0094722406d804a01b21e7c0251bd90af601282bc878f00946a743c1804a35c21dfc0251ae50eae0128d74870f00943434363804a134a198c0250a810c8e029809901aa1492183c7c5109e204c27082531cd90bce11382290d1500761308e7a802f005c00e82f3095904e609c8422860b094c293851f0a4639c2181c2570aad0be61338d9883ff139c0ff8e6285b30b643478bed0d8e1b5443f42d98b6618ec291845b180621f2159c7b51a3a1ffa155c3671b8a01ea142cda9050903261828e12818f1f2c0f7881a80fb1e5406480c70e3a014c009807c85330a6451a81450282286a14cc62916c504e609c83be840b068c22941bf8826092c3c088af10be099410240bb837e02ea148c8770676229a09cc14702b604e20d3c1a718f21f0a09cc4191461047e09e8d49023d018e09c82910532018c583429982760514512429186622d2a142c1bf0905047e08f89f6847b00941f1860683eb14cc22541d39076154c40f41bf96a604dc06a86b301ad063e20b81f4830f02cc3f241718cca1a42075c78501d5049e10c847a81ef0ff41f940f583b608f202bc3cf00ad038612c8e62810f14140c740798396380a02bc52b0dbd0096268853b07ce01e401280f301ea01e2012c0e100f2009404384cd0992145402b897b0b1226d44db89af083a151a070c087099a110c22084ab09921464181807909a214ec1f784f1039901e60128079010e14d426684c90b8614540e989b5136e10342a3407980f2009404381270dae16f203cc02501c201e428740e1899a132428c8057810e061c4da89a7083e25ea012c08700ae009407084c9099a14541ae830700b203d6268853b1a9a0fba070c40109a214ec1f78d7f1a99009602b8087099a1324012835d0a2a0c1c0d781bf00f314d429d853d0a5e374c1c340258856009202bc0f500f2015c07a842d0a1d015e07a805700f324d4328405781ea01e421684cd0992358c13f80870886110425584471b5610a42008291010e14d4266853b088a352c25c805701c101e607a886501ea13342648d6300f2021c0da825d050901e610c80f5024e01e426684c91ac6093429a85c307720fc4043825d04b20be2012c087004a0a3c2f280f71cb5049e04384cd088213242218519095503de0438441088616ac07b40f5824e10ec07a8786824f10ec2ff865081eb09dc07a40f7810e1104221865281eb021c26684410992110c28c84ab0dc5024621886b680130f2c00440878122021c07a80f70e8e1e1a07bc08701ea02440048363099a132428c80f5010e024429a8441088614bc36b82770c3a168207ac0f701ea20aa07bc0871a5e049a07ac087024e03dc07a82e3012200241ec40f5824e14d429782ab0b4208ac07a4127810e024429a853b088611140b88009079e049c2148291053105c604884cd0bb205c40e942ab855614d429d853d0a5e16c41c342ab810e13342ec81d301220aac09383c100120eaa155c087099a17640e9859d012214f40b880090852081c032864b0bb505c61d589b481eb34bc043c683010e08ac22f40878a6a14bc2d1808701ea015c04f86e919bd03d604885350a5e18542d1408789a214ec1f385350a5e167c2d180f5078e06c404884030556021a07ac0f50122009414784d109920c8c20140f58ca2024429a853b088611142b28291076203d46448cde81eb14ec29a8291076211dc012828f0bc60acc6a4888505b224940a0891e812314d429d853d0a5e02442f88171012214d422084430a5e167c2d183c7036203d4688831b0d1505c60b8843a8123134429d83e707da024421683c10a6a13342e181d3079610ac26486d303f61664289807909e916661e983d5085610b426684c91ac619646828624812302440b8c3ed0b31024621d85350882110c297859f0b460f1c0d88d1106be021e6e0809102e20acc29785350b4608bc04387168be324d41c343ed89a214ec1f3853b03ce0fb41e586510a6a13342e181d30856352c02a89ab0f2613d44da43ed8ca20194012828f0a6a134429785f10c06026c73a878307da167a301c4370be319442f885ff880239d22f8c6511ba610ea2edc4cd0992146432c8680885310a44648951022a))) (q (q (ReplayFast.packedGroup 6 0x92014c00d0051005e006801685470034180429f801a0e2214cc00d0a190a3e00683d0851700341c74287801a1e920b8c00d02e10a16006866482e700340b9422f801a1a4a0fdc00d06a90626006868a8193003433d405f801a19aa026c00d0c5d012e0068d5080930034631403f801a197201ec00d0ca900ee0068640803f003400f4039801a017a008c00d045d003e14282b0801b00fc01d8011075e0f7c0258049009a003c0b68369001a00e4193873080731044203870e801b012402683df001e0da4025816d007e00ec00883af0632058c398800d0e1d003e01e80c905150036008803f001e003401c803b14c206241cb8a570292055459581fb05ad00f6064804d07be012401e8365007e00ec00883af001e003401c87010e1a1cdc0c4833b14ba05240aa8b2f174207ee1348108819300fc01d8011075e34040fd403d801e00340f38d9f080214dc07f8109050e00f41da8d1701910a2e00882fc8193058401f803b00220ebc38b872b0bf21b2a01ec31b007e00ec00883af007211e414c80c902460e0401e4287807e00ec00883af076a07ea01ec71716b20e5c56b40118022012c02683e1075a0f62008c30b053e0c6c177804b007e00f401c803b009a079c2008de70a6e0f740fd801108fa12541438db5086211e4064812315ae2d441c2833880230a7c18584011bce0134192800f001a367c08481e706da0bbc008832d1b6a0a3c151828b04b61c2c1c686b085170a7c6f38401007e00e401d828b03120ff419c432d807200ec218852485170f7c01f8039007611e4402828a864b0f7c01f87550e6e1c8c27a87110e9a0ab41fe8bc88617012c026846b183a0f7214fc30b009601240b68431085a0c9400680770022013414f82fa864b00ec01c85250096012401f803902da10c428b86fe83f707ec38a84110e750c6601f803b16b22b5c5b1839919650c2e01c803b0a490c1e2c182bc85fb00fc01d82d997be12345e642d7807e00ec5cf8aeb072e2e920ccc0dd03310b0e2a787c8854f128409a429b86ea15ec36441e38166078c084428b85ae130a137c0030cf60cc2130cb2304e62c2a122c09701cd02fe05f83a70fad08fe1fe804e847b03b43ca80d103c2081a0ccc199042210f210dc2cf01d21772086cd49021900be10d8b3f005e08f456e42258af6168c5f78674805f03b4017816d044a09cc5bb8db3162a025c0a78a40844b2dd46d98b15014a045454b42198376122c3be834e814b02946b4402f847e2b740178218843b0b94310402f805e2df408b8b15044a08fc6d98adc805f00bc5bd842d044900be11f8add00760ee40128b7f005e3524520821d02a22c5210ece751bce1132017c23f15ba00ec1dc8025043a36cc017421d843a08fe112823d96fe055c0a68a410d4e2c52112c21b167d08763ca8adc8437086c56e814116fd086e5bf81450276290458a80ad19da01a40b08309021108663ca8a96842f10040b64215836218fa0c4c32d143d057e1fd8c668197032c11f8a4481eb0f2c2bd80f5198a14c430085a70a360d741af822e81eb0f2c24c84a701ea1ab47188679031202b40af41898796129c25484990c6e10dc33f828a82bf173401240f587960eca05fc3c1189102a60128436800f02a4003804e80df0b0c17e80bf00dd03ae12c81bc810333b4714404f81d61ddc04088bd009e214c153868f17da21ec67587c6809f03ac04088bd0eee0fb445c804f0d1e2fb417c87c68103020440a826f01d630746ce88b904361f1a075c0811a2a2052040c0810eee03d445c87c701d622f41a886a10b9e381469088b481d73074040877704ba1f1c13080f5117233dc30d826d1c0a091445480eb0afa1d1423886d881eb057c45e84ff190222a43e380cd0aea09840ed80810eee04046e280f50c3e058430982130432339a0afc5b70466163c04087770006057c45b84990af20cfa0afc46502bd02060c48d01117a09940ec81e90102094410a41899a02376a0afc50109ce0a3421283ed043903d607a84131a0222f207ac2610aea03340af85f70bea17ec3098bff0d52085c07a81890982170412288bc84370c940548545043616a4027421b8152001c192821b193e15c445b41b5836a340443141b58f6206d43fb82530536153c42841d3844619bc67183f2836b06d442f81bf84d2128a0dac7b104ce00b44284187804a10d208fcc0106320df2085c68b0a3103de2a28d928177009401487970fae111a050cd490a4900a6012802904d21aac13d83c504fa166c11e4087975a2d340a08aee8053009401480a10176097c21580870a0a09f432e859d039e02541dd40bb804a00a42bc80bb0336042c627827d0d5e166c1e340bb87961f5c2bc8505026a149400d81c516b611fa050c44b004a00a424883cb00f6028442288cf003a237a050c44b004a00a4248823b07961f5c050845d01fe24d408f840108da06fa050c02507961f5c2bc842b010e197405d81370142006c1f186af01662d6c1d58c2e817714140e2847f02622d6a014c401089600941e5842b0fae04c4185846d005209343d3827f0b3a221c3d94029879610ac60e802904be08ec13e859d0f66051c3c640299a5e0fc401485590e820cd42ce859104fe061c0da8482805303dc014878d0902074a014c22501ee01ec05d80ff05b216cc014868f1c4a211216cc4e109ba) (ReplayFast.packedGroup 6 0x65c3ca85cd01da30d405780e50902069c283833b04ce1f2401685430a8a107444141a789b613cc283833b0f720c1467d81fd0f3a1a3c0fa8c0d17da0a6c12f81a68453379c1ba821f07de0bd43ca823104521eb2118cde70a12089c01e83f1058508a620a8d07186a03f2113cde7187636cc6aa8667197d088612c8c7c843f36cc6aa80a8843b0b9c2d74217829a054450e420f8ad203da100c461026d00de01b83d6813f027c73f407d8e6601f20cec0b3033907260e4873d043a0dc20fdc5c70b9614dc03f41f583ea34043f341f583f607d43d184f309b20c120fdc4f309b20c1468a87a283eb1d7412a8259001d06b6114822700710676053819d035a081a086c10d026d078e5ee832103c507763ca811083970de415b40c581f203120dec2bd026209ba0d4c1dd0b4d046e284835a822f046c08b89cc82ff28a40ab8ac482eb131c0e640c5818a05fc73a86850136085c0ba81a9009a13b415f843282eb03140bf86851cea06a40fd411586661db4095800e818b05fc6a48275039205fc04d80c50352013413b81750462127c6d540c582fe06f40d482770ac6031413b8275181a003c22f87a70666045437740c58136088c0fd80770026031408e41bd82fe158c13b81bd0a3606240d68df2837b05fc2b1828505d905fe13b817e835309dc13a81ad0352072c0de417f84ea086202fc46904961a7a008c05f007605fc0fa809b14a639d41348da30c4e09e419e829d002107d6123824904ea07d20bfc17f18f9079634f878d08d105fe02f809b14a605fc1348278836f2e1c1688b8a82ff03e413a81ad0c4e08c201dc05f013600ec6088680807731f402f8e7501f61a1404d814506f202440db803b057e00e2025c1af009500ee0bf803a83030ea413f405f80be01e629c839a80bf017c0f2807880bf1df470781bb03020af4608805f07c60de20bbc00f13d604ac54e407983762ef40bb855704161f54134807882ef06ec5de8177073507ae08781c083c70bec01e41dd850a061c1af835d0021076e13a8c3883a70ffc1fe803c838b024c04589fe817702ec21c411f84c6076c2b7811e836716345dc82c1178d060e0cb83e6811b03e40c1406f811a01ba0b8c4b3091100ee01d8170832f10ac0e94035806a065a0ccc24f0365060e07d84b682771c4c5d640cf8532169c1d28dd4814b003c28b845481470544528404585ce1882007c26b1a92003c4f9808b16e9003e09d80a5072a0294572800f008a29243ac81550401011614180a5043e2b92007c00f014a2b940f58aa70146008c5c0819916e2078c1078b8d038a38e2007c13b172e029457281eb154e028c06c8045059e0b2c16982c503ba2e545c88b9d1726003c14f8b810306033c2f585e90c3217841458b6d10e20f0c110428b88b20c4c187812e83070294572821103062dc210fcb9b04ea087a100c275171904ee100813b014a07ac2168e391a9204ba135c0a51c7104ee052826b02750a0e0f58d49041109ae0528689012e38e210fc159171907ae0528ae5043e07ac58e4223885e33ca10fc3a90403029409dcae5168e05045cd40a5814a2d1c5cd813b163a33f413f40a5814a2e6c10f8a4902a2080210fcaa71a921f6c100cdb3163907ae0a68b9a83c72e040d08b7483bb0b141658b9305062e420eac5790b020f720c1c2831b020c442398c1306c505162168688827b060c09e8141028a27446a48a18827b04f46a489f683072d2c56889df02ae35245194057800e224466d83750afe12442bb813108ee0edc02b82b880eb13b43ea81bd00ea060c01c41d3885e00920dfcb9b02e72aec0958a0482e3041c02f407380e60702094c3cb030d00f6094803d10b605c468a84c4807b05cc6f1803d02e2345467c87f510a23a5435085cf1c0a348442a41718ede154401e87af04ce05c20b9c03d02e60bdc3b74173807a34543fa81730cc61a3c5f683510f5d05ce2a68e0510a905c612a81d4807b00f4094cd0110b900f63d7803d10b6216468e81bf0fe900f642c8129007a215c07a885102e61fd4135885d0f5e13dc2e986a50cd209a40b881e282e721640b987af007a215c094885901ea214420982650d8e06563508bff1b8904a60ca812882e7336c42e41298fea2164094804f19b62fdc42e412990b604a40b9885d098a065642c80e11a92088a0b9cd8510b104a6027885b10a20f5c18f812910ba1ebc06684d715fa363c10f4129880e151401e8857032a324c24286a310aa193c25f87f504b61ebc252876e807b216401e812910ba139c180885b03a61312094c173025221742be88510ede0c0442d87af0b8a319412f87f5019a0d5c6b38610825321443b788470602216c2a584fd081e13ec62b86a50d4219842e7828d0bbe120442a844f040207ac66b406180c213f414580550215018627e835d00c100f642c830110b604a43fa803d097e217201ec03d02e713f46404129807a160400181dd083d00f6185885d10a20c0442d84fd0f5e34743fa8257007a13540b9403d9a3a1fd413384130ace15141638d1f07e200f407f81290bf10c2e2be8c84860313f424c828c832b10140ca8d3719250bf61ba8c3b07de10ac0c642f38312175a0f1c66f0a3619dc0e5400d801a078a137c00d04dd02a600680a8830f00340c342d7801a0bca098c00d0261042e006810a8177003405d4025801a)) (q (ReplayFast.packedGroup 6 0xea057c253023d021e057808681eb2c045f1814d167103be01683dc80e701cc5148153149901ce0ad81511641011e023821702fd007e276816700e6007a05fcd670d4209442df8c9b180d018e00180be80bf103469a403d8286018a015c79b0056017c126803d1be6307c302405f9a02200c3f9802b073a017c3ff80ef0ff200b40da840f18ae1a8c32486131a02200c2b787f300560e7402f87ff01de1fe401681b5055a13e42408267019a0e841cf85290772084c0d48587100103be680880308120fe407a8c9310021a842e78cb10c761d8c36087fa80bf03bc3478bed00bd03be26c85ad0a8a03e2015c02b007b1ffc26c805f0d42173c0d2803c80bf340417c88028057340440187f309f615bc015824d04aa1d8c2718e0504be1fec2dd86a50cc237da015cd0110061fcc27d856f0056124c24c87fb1002153426e80f500be1472015cd0110061fcc27d856f0056200407a87f9005a06d42078c57179e1a8c13380cd09ba184c1ab87fb01de1d8a07ac40908c500ae68088030fe613ec01582a901ea1fe420485b90d4a18f41e7851b05d2344a07ac0f5035211046d68b5a80bf1fe4207805e81f3200401e8c1d0a9e0ff440187c90f35032e065816b1265032e0738423085a032a07bcb3b1606052453440cb81e635341f440779596056459d40678196044404d807700ce0faa070c1e903da03145c440db96762b2c0ab8a2c8197036c3f84095854a025410c404581f60112021c0cb0085036e08b8a85025a2762069c6d105fd02463c484130efd02360ec8265046d01e64468879100e15243dd407181f21bec046405f805a06d202ac259002202a2016c05506ea01c402f821f055e01e41d78e31026200b405480f704e609dc0cb80d30a360b6c296407980e2087c02a83af00f23644038805f005a379c054827901ee39d41d4816b02d208540cb851b0476164a03cc05f00e2015401680a9043e0ea40b482751a72081c47187a7001d01c602a837518760fbc012830d0efa00b461d8891032e0dd41f784cf09960154012851904e609dc0388e3101a501c6016805f06ea30ec1f78891032e133c2658055004a146411d8273061a01863ca829480bf015402f8c3b181a31f4139802480bf0154054805f020a01542e680f680bf041402a80251ad2017c181825703b5017e02a8de7004a39d40708055004a087c1d7802d0466065c71880c500be0b6c6f38c3306ea0ec4295818b09d607e202fc51b00bd015602a825900aa01e402a83750442041c0308443083e00341218379085a09ea030c0550a6609641cd405587920dd409880550922224415c8d550c6205e202ac13107920dd402a807105fa087c1db82b900e20f34273806080e3379c1e5802d00f6031c0f8846903de0acc4078e8b19d501566f383cb005a15842c0805500e201ec06381f108d207bc159839d049613dc745823b0b8101c61e68071188e065c216851b04fe35042e840718996133c0c68c4b021602440d8827e80ab16042b08de7079a0f241e5802d049a01c406d825f02420bf428082f300aa34140948197188e0a8462541298a3606ac692412180f6031c0f8846903de0acc1ce824b09ee170435085cf02bd036e1d383cb005a034c13e8431085a063462340d380f611a40f7824b027501c62c083cd07920f2c016827100e208ec17e850119461dd417940718dce09dc13883a7189e09dc13880710279033e04b86a70f5502be057813f16d102be0ac814715b100b628480cf0996311c069842d005a38c405780db079a0f2426380df1886148425587e9046a075423f82b50019037e034852481b702bc06784cb01a624d4623842d098e065c06d87b3066606e4090800e81b702bc06784cb01a624d4623842d032e1d42069c0cf0996311c0cb80af005a38c46f38375082e0e441d883af004a30cc73a83a901b61f3401982c9004200bc39483330f9a07142ca80df070600f406981a30841036e26384cb0a12310c0fc40cf815e00b471885091bce0dd40678e750252062c29583b1075e03dc0cb83a9186637fc0fc80db075210842d581a70a1600ba0d3cab3176a0e0c5e940db807a036c5f08abd07062efa094c129015e033c016842d0d4e2092094cde7005a0fc407b80cf0a1220141e680af07521a9c62384cf1cea05ac4118045039903de1bc837503160ebc6df8432819f02bc6f380a9126a033c0cb82890aa9033e0168de7019e2d4c29240cf815e10e41f280a9005a38c449a85090a4a34143a88281069a141462140af805a38c46f3837518760fbc0cb84cb015e00941e4879f0df2142406782410905033e697819b0006160441640af86ea0fbc2658509187600b4718842d031614ac1d7872f032e1e343e6814d0ddd00b6284822706ea087c6f3802d07de0bd461a8795032e03b407285cd015e033c00c8e51085a133c0b580f70b4a073207bc377083e0b6c31f8521092e19e2067c0ed06ea0fbc356832912fe0b6c33c816b019d03ae63e8273181900b60168de70a12089c1f8821f1122065c3ca802502521c0c1dc848101d61edc43b856909b203da075c4db087e0a4419d820f0f8900b6284822706ea087c1f784cb032e08a40168025025202fc29087950e06115c2a184db01d6105419d8bd881d713cc1f880eb0f920c143ce402d8452379c284822707e20dd410f83ef05ea) (q (ReplayFast.packedGroup 6 0x27640118035161e04241708b2d16520cac1c9806e808f011c04b806a808f0fa461d8dbd0a6214dc21481d3008d013606282788057015c015824d009a05a405e404d802e015a015c057002e05ac126807d011a14c429b8375085201341b08d4907d600ac21787be809b023429b87330efa06ec24583eb188610bc1058115025e0132046c13d07dd01f600280c5049a370c03e813107dd01f6126809a8057367c015833b08a900ae129802a80af01f402983a3020608046a480dd0ce1014e0298137015200b43eb40539a920a9a027c00f167600740178053018a39dc00483f917162f8c36d83e5009e02ba029cc7f0039013e0d083f902c613641ac84270d1e1a6404983490be617bc02781330046114a027c0330062057200ec007183a007402b8551009e076402982bb0202070c25d86f1091d013e419808d0d42173c734804e811b2fac3d040578ece11243c4401d803a015c0468789082a1dca046c01d00ae0bac048808d10661054404409187e20ffc72c8849082a219a046c10100ae32c434783671af602343f0401d85d608fc00e809119621a3c1b38143027e20820a1ccb10d1e0d9c20988331af61f8200ec1430ece1dfc3ad801d009d050e11f846719621a3c1b38de504be172209fcd7b0fa104f61f48131861a1df2063c2a9091a356c16c409f823e02e404f80c680533494014403d8a1200f2097c50903ed04b60e48028825310ec014412385ae00a2090c1ff0051047e2128028823b142461541178a120b32088c5091079042e32b8028821314241a341078a120b7207ac9ab0051039e284835281c30a1401440d59cc600a2063cc8d005102fe3378028817b238c01440b987da00a2057c3cf005102960c48028812b12740144089893600a203fc501005101ee273802880e7139401440718a120daa033c5090969013628484aa8087146c014403d81f601c201dc37b030500a6014803d00763404063403b807a08cc125807f115e00a4234807b18e2233c066826717d61a8c30983571a2a1dea014c07b007a02542bb88cf0052013c6e5869d00e500a604a8221007a025403d807f115e01343bd82550aee233c13380cd01fe31cc38e803b005205c46a48043110213ec243832f0246022201dc03d0aee233c0b0803b02d605a406284870b4e0a640334095983a01ec01e881b119e22040ca8cea80ff01ec67b802d007a013c4678dcb0d42173c0398bf7103501ce01e83f9196205943bd825b1181019e27b88c6807b01cc080803d02c6025403f80730466019c01e83f50a9e094c05280b90fde07c46bd822b0c46097434d82030b6606143b440a580e6094c01e83f502660aac2f6409580fe01cc033803d07ea1e642fe81630202066203fc03d17ee01ce03d855b00ce00f41fa854f108a08ec2068dcb0ade1a8468f85cf09ba351441b8e050f4d019e0338c1d08d1019e67b806703e6092a033cc7100f600f41fa85690a92209c066816307b5014e13280be809b36e412b822b030231f201ecd01009a08cc125803d04d201ec1338bac809b340401e807b07fa02bc03d8d01047601341fe803d0a9e092c413836f0ade12f468f8c9909ba381441b403d80a634540298799017a0ff402688df06de00f42a7807b0aea075c257864507160ee402a4053809a237c422801d00f50136016803d807a094c3ee83bd1af500f62ad882e804b0f2c01240179b76014c00b80ed02da025c026803d00e62ea4532814f166d013600b80ed02da025c63d86d70cfe1e540298067012a0134003834308361fb2026c095002e09d463d86d701da013433f87951b76370c03f80d5044a078a04ac1030089019e00b879500a60d0200bc05318f6019c073807f0206100c298853f0a6e0efc07080f5002e0c5c3ea401781d609d41038045002e02546f580a481eb039c081804500fe14c403382750a6e168c00380eb080e102c03c40e181ce100c070806681cf36ec07a409b8e660472033c053007a36ec13c85630ec1014e6dd827304ee0024029816d01ce03b4081809b00fe370c07581fb000e019c6a480fd0157101c20682388137172c0698be280a7040c02980d500a609cc6dd809b018602ac03f88348137025c6dd809b0a6e01fc023409b8136025c004827704e636ec3f885c700fe370c033800681c702c41d14067868a067c033818e807b040c201803d05de3524276848b06c503866a482730fa9037603f837b0206035c09a407780ee2c9a06cc31500b5032e6b480131ca102de6d781bc812b146c2d381e48013011400280090ba9019e2068b3b00bb052c5814045800a34b201fc0dd01b22a6a013c6f3175900160b58005007e064c2c28067085a00b4065843100ba03ec0178b891572038c0138293008a20e42cb81af16e610a45b7816f16020384108817c804f01742168b8901962ae4071802308622f5c5f183d3082e02dc0e58bca800b00b40658067085a10c420b805d01f60f7400282e705be0a4c0178be317ae2e2455c8bcb004e068404a4067807610b4218802d0196019c0e981e7016a042435782f080cf367c033409581c602da02ec05d085a05ac13b80c5035a0f24065803b023a04bc3578e75016a079a02ec05d020a0dfa02ec10704ee09d404a810701f6042c02e822d07c1042e1478790820f03ec0b6822b1485041611580c481f3100c097403b84b2) (ReplayFast.packedGroup 6 0xc00080b9004a39d400e800101a9000e000855b004a000c006810f0241000e012800100fe000c0328387013a03d2001c01d041100060008025000a000c353855e800700140018273004a36cc35380268007000c002800718f6009400781111b660fc435388190012002a007c0050022000c36b8c7b002636ec007401380520012007c00d004219cc0334005804a000c003800502c6004c0ef8003000a001c0b1800f002700545b0400f823632fa002c005024a001401a87350aaa149404380a70ea5001601a8d49000a12c41b98524800b00d400282b080070074007827f001e000c1158c1b18620432007c00301e61b5c008800d001e030c00c81911a3215e40cd400f8006091443781750381000e0078011001a04141018185040e14e40018c7b0bce083401e8075009603e2007c00f08060ac2007c037001e0ac4004801707ee0f8c6dc8012802f0c5418e8502802708ac00d8207002602dc059878500c602040368d8109bd002e047840d0015005600484028017039c005808e8013002419b8017002a001c1938ca11486007c031881c803f00343c88308802b00dc004846c802702dc0328069102100260048d01002609cc008800d008a005c00d83a9005603241068065000e003c05581728027004c0048d010022001c0558d2b001a07a40228337002e14441d4801504ee00c41a4834b005e06dc09d8bdf1576068401186c4802b005c1d480110036001c055800d002a0a1c2b181be802b005c00a802c802700440068105002e006c1f183a9003a02dc009801e806301cc05f400986ea004463d8009002e006c6d9852c8013002407d8c7b002201d4006402d80ca01a401686d708e900b631a8795027100a608d8cf280430a4c02140058ab6043a000c039004a1a9c0b5816900020ea401b8005085e34540528123002a04b41398207033a14fc1174005806e00b401c80250d4e00140b5816900020384018843300860f8c0198307002a1cfc0144001807200b40008025008a0ea402a800d003a0832000c55b005a00e400681e9004a34ac00d86a7002a05a40b5804507520004017802704e609d40078207050e080c29f81e100ca08bc0bb8197024e06840e2811508a206bc0248517004206cc03c89570d76031c066812b14ed009e013829714a2055c5774039805a00e40128323017500e62928c73004900de2ad800c806b0774120855c806702540448038806309b4085402b84e609d41d48207001900960158221001a00d4012802b006a09cc0188033029a0544510800f1a9204644e94035806200cc0a9814d006a35240308aee806b00c40198153014500ce01580330f2a00d41398340806b00cc3ca80351a9203f201ac051006100ce018805d175a00ac139800f01ee00c408c8d49140900c6018802b002e00b45938b3b00ee056c6ca8a2d0162033a018c02b002e09d413980eb001a00b41518da90196036a015c053002d009613a82730479005e00b813501c6040c06b40118022007612e8259001b00740068025013d007600e800d004a09cc12f802b1cee03140b0800f005e0bac13687391b6610342798b030a22369c5c58abb007e017c0d08023069613a2012c00d003a00ac01286a704e605ac01986af06c200c2019c1c1037639ac0ba4025805600342008e75032e00741f28e77002a09cc0b480bd004a045200ec02b001a00cc00e84011cea1a9c020401d8b9200ac0068db3005600340198c7b07c60074004824d003603fc29680d3009d00ce00680331b76003400e800900561a9c21981cf099e00ec35780408067003401580150d4e1b7422680ad06ea08ba018c0b507cd0076026800d805600c4006801d0411009624581bb188618aa00ec00d0056005406080591cae07aa006c00d004a011c0158525003a02b46aa80d102360c9a012c057006a00ac681802502f605043ab4025805600d40238057001a00942aa82711a06020c16a802f15b2279c0458033006e045c06c810700b62d3c1028b6a806f011c035800d006e0034037406b806a015c2aa802504e200ac74980b50166003402b8047006a01ac1d5805b00df0c9c00e405b85ca016a035c7510b4e0b8c02dc09901b201c2012c4b10056340c043400d80ae00d400681970aa9003602b8047006a00ac006818707aa03c421c80870a4a0f940e3875118860472006c02b006a011c02b801b030e10e41f1875100b600941d5898901be003202dc035008e015c0c38751043a03ba02bc71d0055011e023802b00f602b403f8444808f011c1388128808f09f4292807b00b6047a01ac02b006311bc050402b80ae00ac0078031006a09cc0238a2d02a62942023c15102b62c9a018c035008e03140b0802b00d62c5c58d8a2b006200241308b13166605540d08085158e074460d80ed0c122a0c111802304362cba035c02b001e00d41398051975a053c5344035806a00ac0078273025100d60628047012e05140358d490b4e00ac0078273005e032c07e8295022601440a9815901d22a144ec8acb0046022c07682230532141c1678035161e06ac6b7819080d73524015800f04e6025c035816d048a03b407e86eb052901ae015800f005e09cc0238097028a031420b842f02d2032c0e280fd052a044c283805101ca054c07482cf150a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19923 : (runProg 6 (evenMask 217) (s19923,get4 s19923 0) p19923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h86 h87 h91 h96 h103 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u88 := (R u96 (R u87 (R u86 Z1210 86) 87) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s19923 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z5529,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1334,(R (R Z6877 u64 64) u128 128),Z1334,Z1334⟩,(R u109 Z2376 109),Z3493⟩,⟨⟨(R u4 Z335 4),(R (R Z5713 u103 103) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u1 Z1663 1),Z7064,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2666,Z3854⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z5863,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1942,(R (R Z7289 u64 64) u128 128),Z1942,Z1942⟩,(R u117 (R u87 Z2836 87) 117),Z4480⟩,⟨⟨(R u86 Z895 86),Z6422,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z2149,(R (R Z7696 u64 64) u128 128),Z2149,Z2149⟩,(R u121 Z3039 121),Z5386⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5552,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1418,(R (R Z6916 u64 64) u128 128),Z1418,Z1418⟩,Z2472,Z3595⟩,⟨⟨(R Z384 u88 88),(R Z5746 u103 103),(R Z384 u88 88),(R Z384 u88 88)⟩,⟨Z1761,Z7133,Z1761,Z1761⟩,Z2701,Z3882⟩,⟨⟨(R u14 Z664 14),(R Z6054 u88 88),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1972,Z7366,Z1972,Z1972⟩,(R u57 Z2917 57),(R Z4572 u106 106)⟩,⟨⟨(R u4 Z987 4),Z6654,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2215,(R Z7784 u111 111),Z2215,Z2215⟩,(R Z3100 u128 128),(R Z5424 u91 91)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z5580,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1479,(R (R (R Z6981 u64 64) u88 88) u128 128),Z1479,Z1479⟩,(R u121 (R u117 Z2538 117) 121),Z3696⟩,⟨⟨(R Z487 u78 78),(R Z5775 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u4 Z1822 4),(R Z7176 u88 88),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2729 53),Z4310⟩,⟨⟨(R u15 Z712 15),(R (R Z6165 u64 64) u128 128),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z2038,Z7444,Z2038,Z2038⟩,(R (R u121 Z2945 121) u125 125),Z4664⟩,⟨⟨(R (R u86 (R Z1126 u85 85) 86) u88 88),Z6738,(R (R u86 (R Z1126 u85 85) 86) u88 88),(R (R u86 (R Z1126 u85 85) 86) u88 88)⟩,⟨Z2254,Z7819,Z2254,Z2254⟩,(R Z3237 u61 61),(R (R Z5460 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5677,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u15 Z1565 15),(R Z7028 u111 111),(R u15 Z1565 15),(R u15 Z1565 15)⟩,Z2610,Z3780⟩,⟨⟨(R u4 Z557 4),Z5815,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1860 68),Z7253,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u62 (R u53 Z2761 53) 62),(R Z4367 u91 91)⟩,⟨⟨Z758,(R Z6282 u111 111),Z758,Z758⟩,⟨(R Z2077 u103 103),(R (R Z7478 u64 64) u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z2999,(R Z5326 u91 91)⟩,⟨⟨(R u121 Z1271 121),Z6787,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2294 u106 106),(R (R Z7848 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3413,(R Z5493 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5535 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1339,Z6884,Z1339,Z1339⟩,Z2409,Z3550⟩,⟨⟨(R u4 Z345 4),(R Z5720 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u65 Z1698 65),Z7072,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2671,Z3861⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5958,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1954,Z7303,Z1954,Z1954⟩,Z2859,(R (R Z4514 u103 103) u106 106)⟩,⟨⟨Z917,(R Z6486 u88 88),Z917,Z917⟩,⟨Z2158,(R (R Z7729 u64 64) u128 128),Z2158,Z2158⟩,(R Z3073 u64 64),Z5402⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5558,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1432 96),Z6928,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R Z2480 u64 64),Z3633⟩,⟨⟨(R u65 Z421 65),(R Z5754 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1765,Z7141,Z1765,Z1765⟩,Z2710,Z3886⟩,⟨⟨(R u14 Z668 14),Z6102,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1976,(R (R Z7376 u64 64) u128 128),Z1976,Z1976⟩,(R u57 Z2928 57),(R Z4586 u106 106)⟩,⟨⟨(R u68 Z1004 68),Z6674,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2230,(R Z7791 u111 111),Z2230,Z2230⟩,(R Z3104 u128 128),(R Z5428 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5656 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1498 u85 85) u125 125),(R (R Z7000 u64 64) u128 128),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,Z2560,Z3719⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5780 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u4 Z1831 4),Z7186,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2738 117),(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R u15 Z716 15),Z6214,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z2047,Z7457,Z2047,Z2047⟩,(R u57 Z2949 57),Z4690⟩,⟨⟨(R (R u87 (R Z1176 u85 85) 87) u88 88),Z6744,(R (R u87 (R Z1176 u85 85) 87) u88 88),(R (R u87 (R Z1176 u85 85) 87) u88 88)⟩,⟨Z2273,(R Z7827 u111 111),Z2273,Z2273⟩,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z5467 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5693,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,Z2635,Z3789⟩,⟨⟨(R u4 Z566 4),Z5842,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1871,Z7261,Z1871,Z1871⟩,(R u117 Z2785 117),(R Z4380 u103 103)⟩,⟨⟨(R u96 Z803 96),Z6306,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z2081 u103 103),(R (R (R Z7487 u64 64) u111 111) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u57 Z3003 57),Z5335⟩,⟨⟨Z1288,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1288,Z1288⟩,(R (R (R u109 Z2344 109) u111 111) u125 125),Z3424,(R Z5499 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5539 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1349,(R Z6898 u111 111),Z1349,Z1349⟩,(R u15 Z2419 15),Z3574⟩,⟨⟨(R u4 Z352 4),(R Z5733 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1726,(R Z7079 u111 111),Z1726,Z1726⟩,Z2689,Z3874⟩,⟨⟨(R u14 Z656 14),Z5986,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1962,(R Z7334 u88 88),Z1962,Z1962⟩,(R Z2883 u64 64),(R Z4540 u103 103)⟩,⟨⟨(R Z967 u91 91),Z6594,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2189,(R (R Z7747 u64 64) u128 128),Z2189,Z2189⟩,Z3086,Z5407⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5569,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1444 u91 91),Z6936,(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2498,Z3645⟩,⟨⟨(R u65 Z428 65),(R Z5758 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1789,Z7159,Z1789,Z1789⟩,Z2716,(R Z4272 u103 103)⟩,⟨⟨(R u14 Z672 14),Z6126,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1995,(R (R Z7387 u64 64) u128 128),Z1995,Z1995⟩,(R u121 Z2933 121),Z4596⟩,⟨⟨(R u68 Z1016 68),Z6694,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2238 u111 111),Z7803,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z5445 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5663 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u62 Z1507 62),(R (R Z7008 u64 64) u128 128),(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2585,Z3758⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5787 u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u4 Z1837 4),Z7193,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2747 117),(R Z4350 u91 91)⟩,⟨⟨(R u15 Z720 15),Z6234,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z2055,(R Z7465 u111 111),Z2055,Z2055⟩,(R u62 (R u57 Z2953 57) 62),Z4710⟩,⟨⟨(R (R (R Z1203 u22 22) u23 23) u32 32),Z6755,(R (R (R Z1203 u22 22) u23 23) u32 32),(R (R (R Z1203 u22 22) u23 23) u32 32)⟩,⟨Z2278,Z7835,Z2278,Z2278⟩,Z3337,(R Z5474 u91 91)⟩⟩,⟨⟨⟨Z228,Z5701,Z228,Z228⟩,⟨(R u96 Z1633 96),Z7042,(R u96 Z1633 96),(R u96 Z1633 96)⟩,Z2648,Z3823⟩,⟨⟨(R u68 Z581 68),Z5847,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u117 Z1907 117),Z7274,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2807 53),Z4396⟩,⟨⟨(R u1 Z817 1),Z6326,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2091 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3013 57),Z5359⟩,⟨⟨Z1313,(R Z6845 u111 111),Z1313,Z1313⟩,Z2348,Z3458,(R Z5507 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5546 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1394,Z6908,Z1394,Z1394⟩,Z2458,Z3586⟩,⟨⟨(R u68 Z367 68),(R Z5739 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1736,Z7119,Z1736,Z1736⟩,Z2697,Z3878⟩,⟨⟨(R u14 Z660 14),(R Z6018 u111 111),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1966,(R (R Z7352 u64 64) u128 128),Z1966,Z1966⟩,(R (R Z2909 u88 88) u128 128),(R Z4564 u106 106)⟩,⟨⟨(R u4 Z978 4),Z6634,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2207,(R (R Z7765 u64 64) u128 128),Z2207,Z2207⟩,Z3093,Z5414⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5574,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1471 u61 61),(R Z6943 u111 111),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R (R Z2504 u111 111) u128 128),Z3675⟩,⟨⟨Z440,(R Z5770 u106 106),Z440,Z440⟩,⟨(R Z1814 u103 103),(R (R Z7169 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u53 Z2722 53),Z4297⟩,⟨⟨(R u15 Z708 15),Z6150,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z2032,(R (R Z7394 u64 64) u128 128),Z2032,Z2032⟩,(R u121 Z2938 121),Z4619⟩,⟨⟨(R u86 Z1122 86),Z6713,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2242,(R (R Z7811 u64 64) u128 128),Z2242,Z2242⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z5454 u91 91) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5668 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z7021 u64 64) u128 128),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,Z2602,Z3763⟩,⟨⟨(R u4 Z548 4),Z5807,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1853 68),(R (R Z7201 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u62 (R u53 Z2755 53) 62),(R Z4356 u91 91)⟩,⟨⟨(R u15 Z724 15),Z6266,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z2071,(R Z7471 u111 111),Z2071,Z2071⟩,(R u121 Z2974 121),Z4727⟩,⟨⟨(R u57 Z1242 57),(R (R Z6778 u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2290 u106 106),(R (R (R Z7841 u64 64) u111 111) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3353,(R Z5480 u91 91)⟩⟩,⟨⟨⟨Z281,(R (R Z5708 u103 103) u106 106),Z281,Z281⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z7049,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,Z2660,Z3833⟩,⟨⟨(R u68 Z589 68),Z5856,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1931,(R (R Z7282 u64 64) u128 128),Z1931,Z1931⟩,(R u53 Z2818 53),Z4410⟩,⟨⟨(R u65 Z851 65),Z6342,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u121 Z3027 121),(R Z5376 u106 106)⟩,⟨⟨Z1328,(R (R Z6855 u64 64) u128 128),Z1328,Z1328⟩,(R u62 (R u14 Z2364 14) 62),Z3465,Z5525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5531,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1335,(R (R Z6880 u64 64) u128 128),Z1335,Z1335⟩,(R (R (R Z2400 u78 78) u106 106) u126 126),Z3517⟩,⟨⟨(R u4 Z339 4),(R (R Z5714 u103 103) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u65 Z1689 65),(R Z7065 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2667,Z3858⟩,⟨⟨(R u14 Z607 14),Z5865,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1945,(R (R (R Z7291 u64 64) u111 111) u128 128),Z1945,Z1945⟩,(R u117 Z2843 117),Z4498⟩,⟨⟨(R u86 Z901 86),Z6442,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z2151,(R (R Z7711 u64 64) u128 128),Z2151,Z2151⟩,(R Z3050 u91 91),Z5397⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5553,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1419 u32 32),Z6917,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R Z2475 u64 64),Z3596⟩,⟨⟨(R u1 Z389 1),(R Z5747 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1762 u106 106),(R Z7134 u111 111),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2703,Z3883⟩,⟨⟨(R u14 Z665 14),Z6078,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1973,(R Z7367 u111 111),Z1973,Z1973⟩,(R u57 Z2918 57),(R Z4576 u106 106)⟩,⟨⟨(R u4 Z989 4),(R Z6662 u111 111),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2219,(R (R Z7786 u64 64) u128 128),Z2219,Z2219⟩,(R Z3101 u128 128),(R Z5425 u91 91)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z5581,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1485,(R (R Z6991 u64 64) u128 128),Z1485,Z1485⟩,(R u121 (R u117 Z2544 117) 121),Z3710⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5776 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u4 Z1825 4),Z7183,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2732 53),Z4312⟩,⟨⟨(R u15 Z713 15),(R (R Z6166 u64 64) u128 128),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z2041,Z7449,Z2041,Z2041⟩,Z2946,Z4672⟩,⟨⟨(R (R u86 Z1128 86) u88 88),Z6739,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2256,(R (R Z7822 u64 64) u128 128),Z2256,Z2256⟩,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z5461 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5679,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1566,(R (R Z7030 u64 64) u128 128),Z1566,Z1566⟩,Z2611,Z3784⟩,⟨⟨(R u4 Z560 4),Z5838,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1862 68),(R Z7254 u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2780 117),(R Z4368 u91 91)⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z6286,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R Z2078 u103 103),(R Z7480 u111 111),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u57 Z3000 57),Z5328⟩,⟨⟨(R u121 Z1279 121),Z6789,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2328 109),(R (R (R Z7850 u64 64) u111 111) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3417,(R Z5495 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5536 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1340,Z6885,Z1340,Z1340⟩,(R u15 Z2410 15),Z3563⟩,⟨⟨(R u4 Z346 4),(R Z5721 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u65 Z1700 65),Z7073,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2677,Z3866⟩,⟨⟨(R u14 Z653 14),Z5966,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1957,(R Z7304 u111 111),Z1957,Z1957⟩,Z2878,(R (R Z4516 u103 103) u106 106)⟩,⟨⟨Z926,(R (R (R Z6490 u64 64) u88 88) u128 128),Z926,Z926⟩,⟨Z2159,(R (R (R Z7731 u64 64) u111 111) u128 128),Z2159,Z2159⟩,(R Z3074 u64 64),Z5403⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5566,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1433 96),(R Z6929 u111 111),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2491,Z3637⟩,⟨⟨(R u65 Z422 65),(R Z5755 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1776,(R Z7142 u111 111),Z1776,Z1776⟩,Z2713,(R Z3935 u106 106)⟩,⟨⟨(R u14 Z669 14),Z6106,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1982,(R Z7380 u111 111),Z1982,Z1982⟩,(R (R u57 Z2929 57) u61 61),(R Z4588 u106 106)⟩,⟨⟨(R u68 Z1006 68),(R Z6678 u111 111),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2235,(R (R Z7793 u64 64) u128 128),Z2235,Z2235⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z5430 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5659 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1499 u85 85) u125 125),Z7004,(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,Z2576,Z3729⟩,⟨⟨Z493,(R Z5782 u106 106),Z493,Z493⟩,⟨(R u4 Z1833 4),(R (R Z7187 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2740 117),(R (R Z4332 u91 91) u106 106)⟩,⟨⟨(R u15 Z717 15),Z6218,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z2050,(R Z7458 u111 111),Z2050,Z2050⟩,(R u57 Z2950 57),Z4692⟩,⟨⟨(R (R u87 (R Z1177 u85 85) 87) u88 88),(R Z6745 u111 111),(R (R u87 (R Z1177 u85 85) 87) u88 88),(R (R u87 (R Z1177 u85 85) 87) u88 88)⟩,⟨Z2274,(R (R Z7829 u64 64) u128 128),Z2274,Z2274⟩,(R (R Z3263 u111 111) u125 125),(R (R Z5469 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5694,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1583 96),(R (R Z7036 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2637,Z3794⟩,⟨⟨(R u68 Z574 68),Z5843,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u53 Z1874 53),(R Z7262 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 (R u86 Z2786 86) 117),(R Z4382 u106 106)⟩,⟨⟨(R u96 Z804 96),Z6310,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2082,(R (R Z7488 u64 64) u128 128),Z2082,Z2082⟩,(R u57 Z3010 57),Z5336⟩,⟨⟨Z1299,(R (R Z6838 u64 64) u128 128),Z1299,Z1299⟩,(R (R (R u109 Z2345 109) u111 111) u125 125),Z3428,(R Z5502 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5541 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1364,(R (R Z6900 u64 64) u128 128),Z1364,Z1364⟩,(R u15 Z2420 15),Z3575⟩,⟨⟨(R u4 Z353 4),(R Z5734 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1729,(R (R Z7081 u64 64) u128 128),Z1729,Z1729⟩,Z2693,Z3875⟩,⟨⟨(R u14 Z657 14),Z5990,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1963,(R (R Z7340 u88 88) u111 111),Z1963,Z1963⟩,(R Z2906 u128 128),(R Z4543 u103 103)⟩,⟨⟨Z970,(R (R Z6598 u64 64) u128 128),Z970,Z970⟩,⟨Z2194,(R (R Z7753 u64 64) u128 128),Z2194,Z2194⟩,Z3087,Z5408⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5571,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1447,Z6937,Z1447,Z1447⟩,(R (R Z2501 u111 111) u128 128),Z3651⟩,⟨⟨(R u65 Z430 65),(R Z5760 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1799,(R (R Z7162 u64 64) u128 128),Z1799,Z1799⟩,Z2717,(R Z4275 u106 106)⟩,⟨⟨(R u14 Z675 14),Z6130,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1998,(R Z7389 u111 111),Z1998,Z1998⟩,(R u121 Z2934 121),Z4599⟩,⟨⟨(R (R Z1044 u22 22) u23 23),(R (R Z6698 u64 64) u128 128),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨Z2239,Z7806,Z2239,Z2239⟩,(R u62 (R Z3183 u61 61) 62),(R Z5448 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5665 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R (R Z7015 u64 64) u128 128),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,Z2598,Z3759⟩,⟨⟨(R Z543 u91 91),Z5797,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1838 4),Z7197,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R (R u117 (R Z2752 u85 85) 117) u125 125),(R Z4353 u91 91)⟩,⟨⟨(R u15 Z721 15),(R Z6246 u88 88),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z2056,Z7466,Z2056,Z2056⟩,(R u57 Z2954 57),Z4712⟩,⟨⟨(R (R Z1208 u22 22) u32 32),(R (R Z6763 u64 64) u128 128),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2285,(R (R Z7836 u64 64) u128 128),Z2285,Z2285⟩,Z3341,(R Z5475 u91 91)⟩⟩,⟨⟨⟨(R u86 Z264 86),Z5702,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 Z1635 96),Z7043,(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2649,Z3827⟩,⟨⟨(R u68 Z583 68),Z5849,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z7275 u111 111),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u53 Z2808 53),Z4398⟩,⟨⟨(R u1 Z819 1),Z6330,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u57 Z2093 57),(R (R Z7629 u64 64) u128 128),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3014 57),(R Z5366 u103 103)⟩,⟨⟨Z1316,(R (R Z6847 u64 64) u128 128),Z1316,Z1316⟩,Z2359,Z3460,(R Z5521 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5547 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1398,Z6912,Z1398,Z1398⟩,Z2459,Z3589⟩,⟨⟨(R u68 Z371 68),(R Z5740 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1744,(R Z7125 u111 111),Z1744,Z1744⟩,Z2698,Z3879⟩,⟨⟨(R u14 Z661 14),Z6022,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1968,(R Z7359 u111 111),Z1968,Z1968⟩,(R (R Z2910 u88 88) u128 128),(R Z4566 u106 106)⟩,⟨⟨(R u4 Z980 4),Z6638,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2210,(R (R (R Z7767 u64 64) u111 111) u128 128),Z2210,Z2210⟩,Z3094,(R Z5419 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5576,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1472 u61 61),(R (R Z6945 u64 64) u128 128),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R (R Z2505 u111 111) u128 128),Z3680⟩,⟨⟨(R u14 Z453 14),(R Z5771 u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1815,(R (R (R Z7171 u64 64) u111 111) u128 128),Z1815,Z1815⟩,(R u53 Z2725 53),Z4298⟩,⟨⟨(R u15 Z709 15),Z6154,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z2033,(R (R (R Z7396 u64 64) u111 111) u128 128),Z2033,Z2033⟩,(R u121 Z2942 121),Z4620⟩,⟨⟨(R (R u86 (R Z1123 u85 85) 86) u88 88),Z6716,(R (R u86 (R Z1123 u85 85) 86) u88 88),(R (R u86 (R Z1123 u85 85) 86) u88 88)⟩,⟨Z2243,(R (R Z7814 u64 64) u128 128),Z2243,Z2243⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5455 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5669 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1531 86),Z7023,(R u86 Z1531 86),(R u86 Z1531 86)⟩,Z2606,Z3775⟩,⟨⟨(R u4 Z551 4),Z5810,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1854 68),(R Z7229 u88 88),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2756 53),(R Z4358 u91 91)⟩,⟨⟨(R u15 Z725 15),Z6270,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z2072,Z7472,Z2072,Z2072⟩,(R u121 Z2976 121),(R Z5320 u91 91)⟩,⟨⟨(R u57 Z1248 57),(R Z6781 u88 88),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2291 u106 106),(R (R Z7842 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3355,(R Z5489 u91 91)⟩⟩,⟨⟨⟨(R u15 Z290 15),(R (R Z5710 u103 103) u106 106),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),(R Z7050 u111 111),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,Z2661,Z3835⟩,⟨⟨(R u68 Z590 68),Z5857,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1935,(R Z7284 u111 111),Z1935,Z1935⟩,(R u53 Z2820 53),Z4418⟩,⟨⟨Z864,(R (R Z6346 u64 64) u128 128),Z864,Z864⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u121 Z3028 121),(R Z5378 u106 106)⟩,⟨⟨Z1329,(R (R Z6862 u64 64) u128 128),Z1329,Z1329⟩,(R u62 Z2365 62),Z3467,Z5526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5532 u103 103) u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1336,(R (R (R Z6882 u64 64) u111 111) u128 128),Z1336,Z1336⟩,Z2407,Z3545⟩,⟨⟨(R u4 Z340 4),(R Z5718 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u65 Z1692 65),(R (R Z7067 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2668,Z3859⟩,⟨⟨(R u109 Z644 109),Z5867,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1949,(R (R Z7292 u64 64) u128 128),Z1949,Z1949⟩,(R u117 (R u87 Z2845 87) 117),Z4510⟩,⟨⟨(R u86 Z908 86),(R Z6470 u88 88),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2154,(R (R Z7722 u64 64) u128 128),Z2154,Z2154⟩,Z3052,Z5399⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5554,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1420 u32 32),Z6923,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R Z2477 u64 64),Z3613⟩,⟨⟨(R u65 Z415 65),(R Z5749 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1763 u106 106),Z7135,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2706,Z3884⟩,⟨⟨(R u14 Z666 14),(R Z6090 u111 111),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1974,Z7368,Z1974,Z1974⟩,(R u57 Z2921 57),(R Z4578 u106 106)⟩,⟨⟨(R u4 Z990 4),Z6666,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2224,(R Z7788 u111 111),Z2224,Z2224⟩,Z3102,(R Z5426 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5583,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1495 u85 85) u125 125),Z6997,(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,(R u121 (R u117 Z2550 117) 121),Z3713⟩,⟨⟨(R Z490 u106 106),(R Z5778 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u4 Z1827 4),Z7184,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R u53 Z2736 53) u61 61),(R Z4322 u91 91)⟩,⟨⟨(R u15 Z714 15),Z6206,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z2044,(R Z7450 u111 111),Z2044,Z2044⟩,(R u62 (R u57 Z2947 57) 62),Z4678⟩,⟨⟨(R u87 Z1172 87),Z6740,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2258,(R Z7824 u111 111),Z2258,Z2258⟩,(R (R Z3259 u125 125) u128 128),(R (R Z5463 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5690,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u15 Z1569 15),(R Z7031 u111 111),(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2613,Z3786⟩,⟨⟨(R u4 Z563 4),Z5839,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1863 68),(R (R Z7256 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2782 117),Z4374⟩,⟨⟨(R u15 Z765 15),(R (R Z6290 u64 64) u128 128),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2079 u103 103),(R (R Z7482 u64 64) u128 128),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u57 Z3001 57),(R Z5329 u103 103)⟩,⟨⟨(R u121 Z1280 121),(R Z6790 u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2330 109),(R (R Z7851 u64 64) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3420,(R Z5496 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5537 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1343,Z6886,Z1343,Z1343⟩,(R u15 Z2411 15),Z3566⟩,⟨⟨(R u4 Z347 4),(R Z5722 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1706,Z7076,Z1706,Z1706⟩,Z2680,Z3868⟩,⟨⟨(R u14 Z654 14),Z5970,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1959,(R (R Z7306 u64 64) u128 128),Z1959,Z1959⟩,(R Z2880 u64 64),(R Z4520 u103 103)⟩,⟨⟨Z932,(R (R Z6530 u64 64) u128 128),Z932,Z932⟩,⟨Z2161,(R (R Z7740 u64 64) u128 128),Z2161,Z2161⟩,(R Z3075 u64 64),Z5404⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5567,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1438 96),(R (R Z6931 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2493,Z3642⟩,⟨⟨(R u65 Z424 65),(R Z5756 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1782,(R (R Z7144 u64 64) u128 128),Z1782,Z1782⟩,Z2714,(R Z4254 u91 91)⟩,⟨⟨(R u14 Z670 14),Z6110,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1984,(R (R Z7382 u64 64) u128 128),Z1984,Z1984⟩,(R u121 Z2930 121),Z4593⟩,⟨⟨(R u68 Z1010 68),Z6682,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2236 u111 111),(R (R (R Z7795 u64 64) u111 111) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z5443 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5660 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1500,Z7005,Z1500,Z1500⟩,Z2581,Z3732⟩,⟨⟨(R u15 Z512 15),(R Z5783 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u4 Z1834 4),Z7191,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2742 117),(R Z4334 u91 91)⟩,⟨⟨(R u15 Z718 15),(R Z6222 u111 111),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z2052,(R (R Z7460 u64 64) u128 128),Z2052,Z2052⟩,(R u62 (R u57 Z2951 57) 62),Z4696⟩,⟨⟨(R (R u87 (R Z1178 u85 85) 87) u88 88),(R (R Z6747 u64 64) u128 128),(R (R u87 (R Z1178 u85 85) 87) u88 88),(R (R u87 (R Z1178 u85 85) 87) u88 88)⟩,⟨Z2275,(R (R (R Z7831 u64 64) u111 111) u128 128),Z2275,Z2275⟩,Z3317,(R (R Z5470 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5695,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z7037,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,Z2645,Z3799⟩,⟨⟨(R u68 Z577 68),Z5844,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u117 Z1903 117),Z7263,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 (R u86 Z2789 86) 117),(R Z4384 u106 106)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6318,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2083,(R (R Z7530 u64 64) u128 128),Z2083,Z2083⟩,(R u57 Z3011 57),Z5339⟩,⟨⟨Z1302,Z6839,Z1302,Z1302⟩,(R (R u109 Z2346 109) u125 125),Z3451,(R Z5503 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5544 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1366,Z6902,Z1366,Z1366⟩,(R u15 Z2421 15),Z3583⟩,⟨⟨(R u68 Z361 68),(R Z5735 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1734,(R (R Z7094 u64 64) u128 128),Z1734,Z1734⟩,Z2694,Z3876⟩,⟨⟨(R u14 Z658 14),Z6006,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1964,(R (R (R Z7342 u64 64) u88 88) u128 128),Z1964,Z1964⟩,(R (R Z2907 u88 88) u128 128),(R Z4552 u103 103)⟩,⟨⟨(R u4 Z973 4),(R (R Z6626 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2196,(R (R Z7758 u64 64) u128 128),Z2196,Z2196⟩,Z3088,Z5409⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5572,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1469 u61 61),Z6941,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R Z2502 u111 111),Z3671⟩,⟨⟨(R u65 Z431 65),(R Z5768 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1805,(R Z7164 u111 111),Z1805,Z1805⟩,Z2718,Z4288⟩,⟨⟨(R u15 Z706 15),Z6142,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z2001,(R (R Z7391 u64 64) u128 128),Z2001,Z2001⟩,(R u121 Z2936 121),Z4606⟩,⟨⟨(R u86 Z1119 86),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2240 u111 111),(R (R Z7807 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R u62 Z3184 62) u64 64),(R Z5450 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5666 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u62 (R u14 Z1519 14) 62),Z7018,(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,Z2600,Z3760⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5798,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u68 Z1848 68),Z7198,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2753,(R Z4354 u91 91)⟩,⟨⟨(R u15 Z722 15),Z6250,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2067,(R (R Z7467 u64 64) u128 128),Z2067,Z2067⟩,(R u57 Z2955 57),Z4720⟩,⟨⟨Z1235,Z6775,Z1235,Z1235⟩,⟨Z2287,(R Z7837 u111 111),Z2287,Z2287⟩,Z3351,(R Z5476 u91 91)⟩⟩,⟨⟨⟨(R u86 Z270 86),Z5704,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u96 Z1638 96),Z7044,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2658,Z3829⟩,⟨⟨(R u68 Z586 68),Z5851,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z7279,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u53 Z2809 53),Z4406⟩,⟨⟨(R u65 Z840 65),Z6334,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z3015 57),(R Z5369 u103 103)⟩,⟨⟨Z1326,Z6852,Z1326,Z1326⟩,(R u62 Z2360 62),Z3462,(R Z5522 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5548 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1404,Z6913,Z1404,Z1404⟩,Z2461,Z3591⟩,⟨⟨(R u68 Z373 68),(R Z5743 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1750,(R (R Z7127 u64 64) u128 128),Z1750,Z1750⟩,Z2699,Z3880⟩,⟨⟨(R u14 Z662 14),(R (R Z6026 u64 64) u128 128),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1970,(R (R Z7361 u64 64) u128 128),Z1970,Z1970⟩,(R (R Z2911 u88 88) u128 128),(R Z4567 u106 106)⟩,⟨⟨(R u4 Z982 4),(R Z6642 u111 111),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2212,(R (R Z7768 u64 64) u128 128),Z2212,Z2212⟩,Z3098,(R (R Z5420 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5577,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1473 u61 61),(R (R Z6958 u64 64) u128 128),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u57 (R u53 Z2512 53) 57),Z3684⟩,⟨⟨(R u14 Z459 14),(R Z5773 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1816 u103 103),(R (R Z7172 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u53 Z2726 53),Z4299⟩,⟨⟨(R u15 Z710 15),(R Z6158 u111 111),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z2034,(R (R Z7397 u64 64) u128 128),Z2034,Z2034⟩,(R u121 Z2943 121),Z4651⟩,⟨⟨(R (R u86 (R Z1124 u85 85) 86) u88 88),(R Z6719 u88 88),(R (R u86 (R Z1124 u85 85) 86) u88 88),(R (R u86 (R Z1124 u85 85) 86) u88 88)⟩,⟨Z2245,(R (R (R Z7816 u64 64) u111 111) u128 128),Z2245,Z2245⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5457 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5671 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z7024 u111 111),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,Z2607,Z3776⟩,⟨⟨(R u4 Z554 4),Z5811,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1857 68),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u62 (R u53 Z2758 53) 62),(R Z4365 u91 91)⟩,⟨⟨(R u15 Z727 15),Z6274,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2073,(R (R Z7473 u64 64) u128 128),Z2073,Z2073⟩,(R u121 Z2981 121),(R Z5321 u91 91)⟩,⟨⟨(R u121 Z1268 121),Z6783,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2292 u106 106),(R (R Z7845 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3357,(R Z5490 u91 91)⟩⟩,⟨⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z5711 u103 103) u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R Z7052 u64 64) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,Z2663,Z3837⟩,⟨⟨(R u68 Z592 68),Z5859,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1937,(R (R Z7286 u64 64) u128 128),Z1937,Z1937⟩,(R u117 Z2833 117),Z4420⟩,⟨⟨(R Z885 u22 22),(R (R Z6398 u64 64) u128 128),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2138,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2138,Z2138⟩,(R u121 Z3036 121),(R Z5379 u106 106)⟩,⟨⟨Z1330,(R (R Z6868 u64 64) u128 128),Z1330,Z1330⟩,(R u62 (R u14 Z2367 14) 62),Z3489,Z5527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5533 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1337,(R (R Z6883 u64 64) u128 128),Z1337,Z1337⟩,(R u15 Z2408 15),Z3547⟩,⟨⟨(R u4 Z341 4),(R Z5719 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u65 Z1694 65),Z7071,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2670,Z3860⟩,⟨⟨(R u109 Z645 109),Z5870,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1950,Z7298,Z1950,Z1950⟩,(R u117 (R u87 Z2847 87) 117),Z4512⟩,⟨⟨Z914,(R Z6474 u88 88),Z914,Z914⟩,⟨Z2157,(R (R Z7726 u64 64) u128 128),Z2157,Z2157⟩,Z3072,Z5400⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5555,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1431 96),Z6927,(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R Z2478 u64 64),Z3620⟩,⟨⟨(R u65 Z418 65),(R Z5751 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1764 u106 106),(R (R Z7136 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2709,Z3885⟩,⟨⟨(R u14 Z667 14),(R (R Z6098 u64 64) u128 128),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1975,(R (R Z7369 u64 64) u128 128),Z1975,Z1975⟩,(R u57 Z2922 57),(R Z4579 u106 106)⟩,⟨⟨(R u68 Z999 68),(R (R Z6670 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2225,(R (R Z7790 u64 64) u128 128),Z2225,Z2225⟩,(R Z3103 u128 128),(R Z5427 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5653 u103 103) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1497 u85 85) u125 125),(R Z6998 u111 111),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,(R u121 (R u117 Z2551 117) 121),Z3716⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5779 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u4 Z1828 4),(R Z7185 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2737 117),(R (R Z4326 u91 91) u103 103)⟩,⟨⟨(R u15 Z715 15),Z6210,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z2045,(R (R Z7452 u64 64) u128 128),Z2045,Z2045⟩,(R u57 Z2948 57),Z4683⟩,⟨⟨(R u87 Z1175 87),Z6742,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2264,(R (R Z7826 u64 64) u128 128),Z2264,Z2264⟩,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z5466 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5692,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u15 Z1572 15),(R (R Z7033 u64 64) u128 128),(R u15 Z1572 15),(R u15 Z1572 15)⟩,Z2634,Z3787⟩,⟨⟨(R u4 Z564 4),Z5840,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1864 68),Z7260,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 (R u86 Z2783 86) 117),Z4376⟩,⟨⟨(R u15 Z767 15),(R Z6302 u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2080 u103 103),(R (R Z7485 u64 64) u128 128),(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u57 Z3002 57),Z5333⟩,⟨⟨(R Z1282 u91 91),(R (R Z6792 u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R Z7852 u64 64) u111 111) u128 128),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3422,(R Z5498 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5538 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1347,Z6892,Z1347,Z1347⟩,Z2418,Z3569⟩,⟨⟨(R u4 Z351 4),(R Z5724 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1712,Z7078,Z1712,Z1712⟩,Z2681,Z3873⟩,⟨⟨(R u14 Z655 14),Z5974,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1961,(R (R Z7331 u64 64) u128 128),Z1961,Z1961⟩,(R Z2881 u64 64),(R Z4528 u103 103)⟩,⟨⟨(R u87 Z950 87),(R (R Z6566 u64 64) u128 128),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2162,(R Z7745 u111 111),Z2162,Z2162⟩,(R Z3078 u64 64),Z5405⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5568,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1439 96),(R Z6934 u88 88),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2495,Z3644⟩,⟨⟨(R u65 Z427 65),(R Z5757 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1787,(R (R Z7151 u64 64) u128 128),Z1787,Z1787⟩,Z2715,Z4258⟩,⟨⟨(R u14 Z671 14),(R Z6122 u88 88),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1986,(R Z7385 u111 111),Z1986,Z1986⟩,(R u121 Z2932 121),Z4595⟩,⟨⟨(R u68 Z1012 68),(R (R Z6686 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2237 u111 111),(R (R Z7802 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z5444 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5662 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u14 Z1506 14),(R Z7006 u111 111),(R u14 Z1506 14),(R u14 Z1506 14)⟩,Z2582,Z3756⟩,⟨⟨Z517,(R Z5785 u106 106),Z517,Z517⟩,⟨(R u4 Z1836 4),Z7192,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2744 117),(R Z4346 u91 91)⟩,⟨⟨(R u15 Z719 15),(R (R Z6230 u64 64) u128 128),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z2053,Z7461,Z2053,Z2053⟩,(R u62 (R u57 Z2952 57) 62),Z4707⟩,⟨⟨(R (R u87 (R Z1179 u85 85) 87) u88 88),Z6749,(R (R u87 (R Z1179 u85 85) 87) u88 88),(R (R u87 (R Z1179 u85 85) 87) u88 88)⟩,⟨Z2276,(R Z7834 u111 111),Z2276,Z2276⟩,Z3331,(R (R Z5472 u91 91) u106 106)⟩⟩,⟨⟨⟨(R Z225 u85 85),Z5699,(R Z225 u85 85),(R Z225 u85 85)⟩,⟨(R u87 Z1594 87),Z7038,(R u87 Z1594 87),(R u87 Z1594 87)⟩,Z2647,Z3806⟩,⟨⟨(R u68 Z580 68),Z5846,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z7264 u64 64) u128 128),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,Z2806,Z4388⟩,⟨⟨(R u1 Z814 1),Z6322,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2086 57),(R (R Z7563 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3012 57),(R Z5353 u106 106)⟩,⟨⟨Z1311,Z6844,Z1311,Z1311⟩,(R (R (R u109 Z2347 109) u111 111) u125 125),Z3456,(R Z5505 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5545 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1367,Z6907,Z1367,Z1367⟩,Z2454,Z3585⟩,⟨⟨(R u68 Z365 68),(R Z5737 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1735,(R (R (R Z7117 u64 64) u88 88) u128 128),Z1735,Z1735⟩,Z2696,Z3877⟩,⟨⟨(R u14 Z659 14),Z6010,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1965,(R Z7350 u111 111),Z1965,Z1965⟩,(R Z2908 u88 88),(R Z4556 u106 106)⟩,⟨⟨(R u4 Z976 4),Z6630,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2198,(R (R Z7762 u64 64) u128 128),Z2198,Z2198⟩,Z3092,Z5412⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5573,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1470 u61 61),Z6942,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R (R Z2503 u111 111) u128 128),Z3674⟩,⟨⟨Z436,(R Z5769 u106 106),Z436,Z436⟩,⟨(R Z1813 u103 103),(R (R Z7166 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u53 Z2721 53),Z4291⟩,⟨⟨(R u15 Z707 15),Z6146,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z2030,(R Z7392 u111 111),Z2030,Z2030⟩,(R u121 Z2937 121),Z4608⟩,⟨⟨(R u86 Z1121 86),(R (R Z6710 u64 64) u128 128),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2241 u111 111),Z7810,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3211,(R Z5453 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5667 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1527 96),(R Z7019 u111 111),(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2601,Z3762⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5801,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u68 Z1851 68),(R Z7199 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2754 53),(R Z4355 u91 91)⟩,⟨⟨(R u15 Z723 15),Z6254,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z2070,Z7468,Z2070,Z2070⟩,(R u57 Z2956 57),Z4726⟩,⟨⟨(R u57 Z1239 57),(R Z6776 u111 111),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2289 u106 106),(R (R Z7839 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3352,(R Z5477 u91 91)⟩⟩,⟨⟨⟨(R Z276 u78 78),Z5706,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1644 96),Z7046,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2659,Z3830⟩,⟨⟨(R u68 Z587 68),Z5853,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1924,(R Z7280 u111 111),Z1924,Z1924⟩,(R u53 Z2817 53),Z4408⟩,⟨⟨(R u65 Z845 65),(R Z6338 u111 111),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2125 121),(R (R (R Z7659 u64 64) u88 88) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3026 121),(R Z5375 u106 106)⟩,⟨⟨Z1327,(R Z6853 u111 111),Z1327,Z1327⟩,(R u62 Z2362 62),Z3463,Z5523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5550 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1415 u32 32),(R Z6914 u111 111),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2463,Z3593⟩,⟨⟨(R u68 Z378 68),(R Z5744 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1760 u106 106),Z7128,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2700,Z3881⟩,⟨⟨(R u14 Z663 14),Z6034,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1971,Z7365,Z1971,Z1971⟩,(R u57 Z2914 57),(R Z4568 u106 106)⟩,⟨⟨(R u4 Z984 4),(R (R Z6650 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2214,(R Z7779 u111 111),Z2214,Z2214⟩,(R Z3099 u128 128),(R (R Z5421 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5578,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1476,(R (R Z6970 u64 64) u128 128),Z1476,Z1476⟩,(R u57 (R u53 Z2518 53) 57),Z3691⟩,⟨⟨Z464,(R Z5774 u106 106),Z464,Z464⟩,⟨(R Z1817 u103 103),Z7173,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u53 Z2728 53),Z4303⟩,⟨⟨(R u15 Z711 15),Z6162,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z2035,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2035,Z2035⟩,(R u121 Z2944 121),Z4662⟩,⟨⟨(R (R u86 (R Z1125 u85 85) 86) u88 88),Z6733,(R (R u86 (R Z1125 u85 85) 86) u88 88),(R (R u86 (R Z1125 u85 85) 86) u88 88)⟩,⟨Z2248,(R (R Z7817 u64 64) u128 128),Z2248,Z2248⟩,(R (R Z3235 u61 61) u64 64),(R (R Z5458 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5676,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1553,(R (R Z7026 u64 64) u128 128),Z1553,Z1553⟩,Z2608,Z3778⟩,⟨⟨(R u4 Z555 4),Z5813,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1859 68),(R (R Z7247 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2759 53),(R Z4366 u91 91)⟩,⟨⟨(R u15 Z728 15),Z6278,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2076,(R Z7476 u111 111),Z2076,Z2076⟩,(R (R Z2998 u106 106) u126 126),(R Z5323 u91 91)⟩,⟨⟨(R u121 Z1270 121),Z6784,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2293,(R (R (R Z7847 u64 64) u111 111) u128 128),Z2293,Z2293⟩,Z3359,(R Z5491 u91 91)⟩⟩,⟨⟨⟨Z334,(R (R Z5712 u103 103) u106 106),Z334,Z334⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z7053,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,Z2665,Z3840⟩,⟨⟨Z599,Z5861,Z599,Z599⟩,⟨Z1939,(R Z7287 u111 111),Z1939,Z1939⟩,(R u117 Z2834 117),(R Z4472 u103 103)⟩,⟨⟨(R u86 Z891 86),(R Z6402 u88 88),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z2147,(R (R (R (R Z7686 u64 64) u88 88) u111 111) u128 128),Z2147,Z2147⟩,(R u121 Z3037 121),Z5383⟩,⟨⟨Z1331,(R (R Z6873 u64 64) u128 128),Z1331,Z1331⟩,(R u62 (R u14 Z2368 14) 62),Z3491,Z5528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19923 ok19923)
