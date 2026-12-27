import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s31256 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 9298077846437966217268) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 1022413882368851988) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 1153029267081691162) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 16040583311) (lf 8855446063959214129210) (lf 16040583311) (lf 16040583311)) (node (lf 101553901350691461298454544) (lf 1022431476434206768) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419347121) (lf 8560118009296671146032) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429659287) (lf 123154228576334) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424645268) (lf 123153356161102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509721) (lf 7231916387398939181068) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528440295513) (lf 1153049060707205182) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1812127759) (lf 1144052852877934716) (lf 1812127759) (lf 1812127759)) (node (lf 516155) (lf 1035951067651424352) (lf 516155) (lf 516155)) (node (lf 140752589553824) (lf 6936768486617095995412) (lf 140752589553824) (lf 140752589553824)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3293529) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 8412697181293080428596) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 124804636835862) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 7969786161343779700768) (lf 2056395) (lf 2056395))) (node (node (lf 9731956875) (lf 810742499986800684) (lf 9731956875) (lf 9731956875)) (node (lf 16174686381) (lf 112158239735884) (lf 16174686381) (lf 16174686381)) (node (lf 712787) (lf 1022431477239513148) (lf 712787) (lf 712787)) (node (lf 974931) (lf 7969885249331675054128) (lf 974931) (lf 974931))) (node (node (lf 12416393367) (lf 1008923973335646294) (lf 12416393367) (lf 12416393367)) (node (lf 1107986675349635222) (lf 1144052852273938510) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332555817037) (lf 666610816350584846) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056379) (lf 1153049062452035672) (lf 2056379) (lf 2056379))) (node (node (lf 2617548835) (lf 837764096744439852) (lf 2617548835) (lf 2617548835)) (node (lf 4094042145) (lf 9298240003512342544486) (lf 4094042145) (lf 4094042145)) (node (lf 107598678076771388835266596) (lf 1153040261795479572) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178789))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 9372026952319524274228) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 1022418281220735008) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980517101) (lf 1153029267484344352) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940559) (lf 1144013269854748679) (lf 14026940559) (lf 14026940559)) (node (lf 1532083) (lf 1008918474770874444) (lf 1532083) (lf 1532083)) (node (lf 12544308438262711205956) (lf 140754334285892) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1859763) (lf 7969876246530466807864) (lf 1859763) (lf 1859763))) (node (node (lf 14698111123) (lf 1035951068658057312) (lf 14698111123) (lf 14698111123)) (node (lf 34638576115739) (lf 1035945570093285462) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523620431) (lf 6936696425724523053070) (lf 8523620431) (lf 8523620431)) (lf 14093884496544902529086)) (node (node (lf 88255274378863047984037892) (lf 8855401020266358947884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5167947843) (lf 1022418279878557708) (lf 5167947843) (lf 5167947843)) (node (lf 9076870068535266394278) (lf 7231916392896497319958) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244337))) (node (node (node (lf 1253521) (lf 3539313) (lf 1253521) (lf 1253521)) (node (lf 103915460010125) (lf 1135009369000886330) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139599) (lf 1022431475628900388) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194343) (lf 1153024869706203172) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 1026932874287022156) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 1008923970718318670) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 17181925468) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 882808887232200764) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684796045) (lf 1135033558995271782) (lf 12684796045) (lf 12684796045)) (node (lf 68723570860077) (lf 9298185953719744233562) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321697) (lf 1153035863346249742) (lf 6510321697) (lf 6510321697)) (lf 3195139)) (node (node (lf 8412526040113757855876) (lf 9372026947921477763116) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 1022418280012775438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404873) (lf 140747555438614) (lf 132506789404873) (lf 132506789404873)) (lf 3522875)))) (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 1008905279020580916) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 1022425976996937748) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 140747823874074) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 1071961176731369614) (lf 1026922977675739194) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132506252353741) (lf 140752723509296) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506789224625) (lf 7969840213335401267248) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910037) (lf 131948912164869) (lf 1677910037) (lf 1677910037)) (node (lf 12819308695) (lf 1080989262411497550) (lf 12819308695) (lf 12819308695)) (node (lf 119311374549144) (lf 1153018271025725452) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496543863466164312) (lf 1044942872669552708) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 516123) (lf 7896017206044386557996) (lf 516123) (lf 516123)) (node (lf 1564859) (lf 9372026976508780085344) (lf 1564859) (lf 1564859)) (node (lf 843875) (lf 7231952420594004721684) (lf 843875) (lf 843875)) (lf 3162383))) (node (node (node (lf 565253) (lf 3473755) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 9371927873127721943092) (lf 3959791659) (lf 3959791659)) (node (lf 5302214667) (lf 1022407285701640218) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 7010591498306157215776) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 1135001672419213319) (lf 2214731791) (lf 2214731791)) (node (lf 132503030833297) (lf 8412679180088710447180) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 1044959920737026108) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 972874282710007856) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 1144031962022789206) (lf 14563877013) (lf 14563877013)) (node (lf 3825639465) (lf 9298140915524447191126) (lf 3825639465) (lf 3825639465)) (node (lf 6510321741) (lf 6789077437138304417806) (lf 6510321741) (lf 6510321741)) (lf 14020088513050675216444)) (node (node (lf 87650737709102135901454371) (lf 8265060173910305767468) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1441185969645944864) (lf 9372081023002843512934) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9003074085041039229124) (lf 6493947550754970746902) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309861))) (node (node (node (lf 335889) (lf 3457383) (lf 335889) (lf 335889)) (node (lf 33538124898341) (lf 8043699252721969889338) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939107644646129676) (lf 1022425977802244128) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676941) (lf 972865486616985632) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 1008908580172857402) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 8855464088253328293964) (lf 12550824083) (lf 12550824083)) (node (lf 12544308438262711091220) (lf 1044959921408114758) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8389599349) (lf 972878680756518968) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073868947) (lf 1144037459110920199) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 9372026971011221946454) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523571287) (lf 1153009475066789902) (lf 8523571287) (lf 8523571287)) (lf 1153061709118554302)) (node (node (lf 99517145063587) (lf 8265123224305089069100) (lf 99517145063587) (lf 99517145063587)) (node (lf 6778626117) (lf 1022425976460066828) (lf 6778626117) (lf 6778626117)) (node (lf 66527500755045) (lf 828744800982728726) (lf 66527500755045) (lf 66527500755045)) (lf 3391797))) (node (node (node (lf 1646745) (lf 3539315) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 8486466146488078221370) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465167) (lf 140752723410980) (lf 5436465167) (lf 5436465167)) (node (lf 1958119) (lf 7010555472807673069606) (lf 1958119) (lf 1958119))) (node (node (lf 12013756563) (lf 1135019265344110668) (lf 12013756563) (lf 12013756563)) (node (lf 134702859493557) (lf 117655797940302) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108004270019068054) (lf 6493920523659648335884) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147495) (lf 7969930291925018607676) (lf 8121147495) (lf 8121147495))) (node (node (lf 103364428988556) (lf 1144040758250029158) (lf 103364428988556) (lf 103364428988556)) (node (lf 68723570810925) (lf 9298194960918998990938) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800657) (lf 5903633724897170210836) (lf 53332555800657) (lf 53332555800657)) (lf 3416479)) (node (node (lf 1324114368224616454) (lf 837768491972378676) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 127008023044291) (lf 1022425976594284558) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080992019110461640) (lf 720660608948895770) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1135006070466002996) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 1044959918052671508) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 7969732118148251156512) (lf 1941707) (lf 1941707))) (node (node (lf 9887797121270329483268) (lf 3408255) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288703017) (lf 1144016568390189114) (lf 3288703017) (lf 3288703017)) (node (lf 132506252353681) (lf 1022431476971077688) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 7231979457584931782704) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214797333) (lf 138546787237893) (lf 2214797333) (lf 2214797333)) (node (lf 16577405079) (lf 126451891093582) (lf 16577405079) (lf 16577405079)) (node (lf 6241869851) (lf 8560136003903971360780) (lf 6241869851) (lf 6241869851)) (node (lf 13872496542763149099064) (lf 1153035867104346182) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 516111) (lf 9297969755648862617644) (lf 516111) (lf 516111)) (node (lf 4228358201) (lf 1035953266674679908) (lf 4228358201) (lf 4228358201)) (node (lf 1892579) (lf 7231970434992514236436) (lf 1892579) (lf 1892579)) (lf 3277077))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 1417387) (lf 9298167918430513791028) (lf 1417387) (lf 1417387)) (node (lf 13758980235) (lf 1022431474957811738) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 7010609512704666730528) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 1144008872412823596) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 8412697194487219961932) (lf 3557187619) (lf 3557187619)) (node (lf 5973368853) (lf 1022431477373730878) (lf 5973368853) (lf 5973368853)) (node (lf 2007267) (lf 7010609525898806263864) (lf 2007267) (lf 2007267))) (node (node (lf 7969822190145161576596) (lf 1080983764853276677) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8120639513) (lf 8855446079352376918102) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861196) (lf 675618015605342222) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 141304224719037)) (node (node (lf 8338730055520019054755) (lf 9371864818334892130348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 1144052852273938552) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 6936696430122569564182) (lf 1892455) (lf 1892455)) (lf 3260711))) (node (node (node (lf 79791760605869320014184452) (lf 3441003) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 9298077849736501100602) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 1044959918857977888) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 7010555471708161441828) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 1144016568994218042) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 1035940072535146572) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 1044959922079203408) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 7231979464182001549372) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797005) (lf 1080989263955099748) (lf 10805797005) (lf 10805797005)) (node (lf 9224218816401005428890) (lf 8412724223781565628506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1040475) (lf 846754801445732366) (lf 1040475) (lf 1040475)) (lf 141304358904033)) (node (node (lf 125906229436579) (lf 9298140892434703007788) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840344261) (lf 1044959917515800588) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 1153024868766679062) (lf 62129454227529) (lf 62129454227529)) (lf 3522869))) (node (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 12819243179) (lf 9371909862027747311674) (lf 12819243179) (lf 12819243179)) (node (lf 1712209) (lf 1022431475763118118) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 7010609516003201613862) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3556941843) (lf 1144026464598868044) (lf 3556941843) (lf 3556941843)) (node (lf 103915996881045) (lf 1026940568519524430) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 6936696424625011425292) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 972880879779774524) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128795) (lf 1144046255808168048) (lf 4228128795) (lf 4228128795)) (node (lf 12685107373) (lf 1135026961187274842) (lf 12685107373) (lf 12685107373)) (node (lf 12986944727638820388896) (lf 6493947549655459119124) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3178761)) (node (node (lf 15503532199) (lf 8412553066105004310580) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575395639430) (lf 137998239498254) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110232232) (lf 7969786158045244817434) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3490115)))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 963869284357554228) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 1022418280549646358) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 6789194540624220913696) (lf 1958091) (lf 1958091))) (node (node (lf 13758505101) (lf 8926117895) (lf 13758505101) (lf 13758505101)) (node (lf 7583703057) (lf 1008918473160114252) (lf 7583703057) (lf 7583703057)) (node (lf 1080987069898653840) (lf 1044959920468590648) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974965) (lf 1153025970023153712) (lf 974965) (lf 974965))) (node (node (lf 5972959257) (lf 139646903238734) (lf 5972959257) (lf 5972959257)) (node (lf 16577454231) (lf 1135039055815114830) (lf 16577454231) (lf 16577454231)) (node (lf 137453652033690) (lf 1153035863212032012) (lf 137453652033690) (lf 137453652033690)) (node (lf 1007675) (lf 1153040265822011472) (lf 1007675) (lf 1007675))) (node (node (lf 794657) (lf 8043618180232095678508) (lf 794657) (lf 794657)) (node (lf 4228325409) (lf 9372026978707803340900) (lf 4228325409) (lf 4228325409)) (node (lf 59930430971941) (lf 1153025968144105492) (lf 59930430971941) (lf 59930430971941)) (lf 3277079))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 1400995) (lf 1026919679140855860) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 1044959918455324698) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 1153024869437767712) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 981883680853491717) (lf 5436219409) (lf 5436219409)) (node (lf 1482931) (lf 9298140910026889052236) (lf 1482931) (lf 1482931)) (node (lf 6241853461) (lf 1022435875822960708) (lf 6241853461) (lf 6241853461)) (node (lf 2023635) (lf 1153024871048380472) (lf 2023635) (lf 2023635))) (node (node (lf 6107389979) (lf 1144034161046044762) (lf 6107389979) (lf 6107389979)) (node (lf 101716906541208) (lf 8855464093750886432854) (lf 101716906541208) (lf 101716906541208)) (node (lf 794715) (lf 7010456380421731205134) (lf 794715) (lf 794715)) (lf 1153060609606975676)) (node (node (lf 55528357437477) (lf 1026915279751987244) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161584323) (lf 1022405085738827788) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 1153009475603660822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391789))) (node (node (node (lf 1187973) (lf 3408241) (lf 1187973) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 1026922976333381690) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062963875027697804) (lf 1022418281489170468) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584211023) (lf 7010609514903689986084) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422773267) (lf 981896874993221639) (lf 3422773267) (lf 3422773267)) (node (lf 93091568025198314593337380) (lf 9372026965513663807564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 140751984681048) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 855787289467928636) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684845197) (lf 1144039658134208519) (lf 12684845197) (lf 12684845197)) (node (lf 4094124077) (lf 9371954915616207143002) (lf 4094124077) (lf 4094124077)) (node (lf 1040463) (lf 1153029266276384782) (lf 1040463) (lf 1040463)) (lf 1157564759124345056)) (node (node (lf 6641602578041397330052) (lf 9371954890327439704108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026932878448541828) (lf 1022405085873045518) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642281) (lf 891795195766030358) (lf 66528037642281) (lf 66528037642281)) (lf 3391803))) (node (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (node (lf 12819243151) (lf 981886981401952314) (lf 12819243151) (lf 12819243151)) (node (lf 62127843418185) (lf 1022418282294476848) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312604388730732592) (lf 7010591507102250238000) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147957909) (lf 119852807864325) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 1135026961187029070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901705) (lf 6936714439023520940044) (lf 8120901705) (lf 8120901705)) (node (lf 2089207) (lf 1153049060572987452) (lf 2089207) (lf 2089207))) (node (node (lf 270359) (lf 139647037456504) (lf 270359) (lf 270359)) (node (lf 16980091061) (lf 8855464099248444571744) (lf 16980091061) (lf 16980091061)) (node (lf 141302345375905) (lf 1153009475469443092) (lf 141302345375905) (lf 141302345375905)) (lf 3293449)) (node (node (lf 1892519) (lf 8043699249423435006004) (lf 1892519) (lf 1892519)) (node (lf 5973286983) (lf 1022401787740766228) (lf 5973286983) (lf 5973286983)) (node (lf 1007725) (lf 846761398515499034) (lf 1007725) (lf 1007725)) (lf 3227975))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 9371864822732938641460) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 1022418280415428628) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 891797394789285914) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 855780697633505422) (lf 9298167921729048674362) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 101553901350691461164236816) (lf 1022435874480783408) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057660081) (lf 1153022671488221232) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429642899) (lf 123154362794062) (lf 14429642899) (lf 14429642899)) (node (lf 12819308723) (lf 1135030259721961550) (lf 12819308723) (lf 12819308723)) (node (lf 123159866687688) (lf 7674638245168773726220) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440295481) (lf 936856480807256132) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 4228079639) (lf 6862999537914772619308) (lf 4228079639) (lf 4228079639)) (node (lf 8523341883) (lf 9298194964217533874272) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214162190496) (lf 7010555462912068419604) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3260685))) (node (node (node (lf 106501) (lf 3359067) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 8855419039062914973748) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 1044959918186889238) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 792721501521838112) (lf 2056363) (lf 2056363))) (node (node (lf 79174434898054) (lf 837764092583575557) (lf 79174434898054) (lf 79174434898054)) (node (lf 16174686377) (lf 1135019264605536332) (lf 16174686377) (lf 16174686377)) (node (lf 745555) (lf 972880880249536572) (lf 745555) (lf 745555)) (node (lf 974899) (lf 1153030368069730352) (lf 974899) (lf 974899))) (node (node (lf 14563877015) (lf 1026938371845161046) (lf 14563877015) (lf 14563877015)) (node (lf 1107989974287171734) (lf 8265123247394833252438) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6241869901) (lf 1153002877996924942) (lf 6241869901) (lf 6241869901)) (node (lf 2072701) (lf 140753058463836) (lf 2072701) (lf 2072701))) (node (node (lf 2885984291) (lf 9297996777246626889772) (lf 2885984291) (lf 2885984291)) (node (lf 3825606689) (lf 9372026979807314968678) (lf 3825606689) (lf 3825606689)) (node (lf 134705812644037) (lf 140747421220884) (lf 134705812644037) (lf 134705812644037)) (lf 3195173))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 1144013269855305780) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 1022420480244023328) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177933) (lf 7969930276531855818784) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715085) (lf 1144013270459334708) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 9298167931624653324364) (lf 1466531) (lf 1466531)) (node (lf 12544308438262711205908) (lf 1022431477910601798) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1728691) (lf 882806688208945208) (lf 1728691) (lf 1728691))) (node (node (lf 12550627467) (lf 1135030260460388448) (lf 12550627467) (lf 12550627467)) (node (lf 32439015923739) (lf 9371981935014948159574) (lf 32439015923739) (lf 32439015923739)) (node (lf 794703) (lf 7010483402019495477262) (lf 794703) (lf 794703)) (lf 141304358887615)) (node (node (lf 88255274414891845003001860) (lf 963864886311043116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6778560579) (lf 1022420478901846028) (lf 6778560579) (lf 6778560579)) (node (lf 9076870067985174806694) (lf 7969786155846221561878) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309873))) (node (node (node (lf 1384593) (lf 3359091) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 1144016568389845050) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465223) (lf 1022435873675477028) (lf 5436465223) (lf 5436465223)) (node (lf 17114734831) (lf 855774095328395300) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111059) (lf 1035940073541779532) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 1026938369496236110) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 140753059471464) (lf 135804116066455) (lf 135804116066455)) (node (lf 138554908639412) (lf 1153029269363392572) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 87971266199692) (lf 1144040757645852677) (lf 87971266199692) (lf 87971266199692)) (node (lf 4094074925) (lf 9371972930014716657754) (lf 4094074925) (lf 4094074925)) (node (lf 6510288977) (lf 1153040261392826382) (lf 6510288977) (lf 6510288977)) (lf 3227907)) (node (node (lf 1368103) (lf 1144008871808794668) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1022420479036063758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 1153049058022850582) (lf 132506789404841) (lf 132506789404841)) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 1026919677798498356) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 1022431474555158548) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1153049058291286042) (lf 1958125) (lf 1958125))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176731336846) (lf 9371972912422530613306) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123709085556881) (lf 140754334122032) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419117745) (lf 846773493143404592) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214797335) (lf 131948912164871) (lf 2214797335) (lf 2214797335)) (node (lf 16577454265) (lf 125352379449422) (lf 16577454265) (lf 16577454265)) (node (lf 123159866572952) (lf 828739303424589836) (lf 123159866572952) (lf 123159866572952)) (node (lf 13872496543863466164280) (lf 140750642446404) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228046863) (lf 8043591158634331406380) (lf 4228046863) (lf 4228046863)) (node (lf 17114325179) (lf 1135030259722158176) (lf 17114325179) (lf 17114325179)) (node (lf 811075) (lf 7969822183543728963604) (lf 811075) (lf 811075)) (lf 3211535))) (node (node (node (lf 1155205) (lf 3490139) (lf 1155205) (lf 1155205)) (node (lf 3959775267) (lf 8412724202890844700724) (lf 3959775267) (lf 3959775267)) (node (lf 6107521035) (lf 1022413882771505178) (lf 6107521035) (lf 6107521035)) (node (lf 7584194661) (lf 7674674284960909033504) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 1144008871808172037) (lf 3288473615) (lf 3288473615)) (node (lf 1080961228892078224) (lf 8486466156383682871372) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569923) (lf 140752723607612) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 1153040263674527792) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 1144031961552699399) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 9371927891819419615318) (lf 3825639449) (lf 3825639449)) (node (lf 8389402717) (lf 6936651389728249266190) (lf 8389402717) (lf 8389402717)) (lf 14020088513050138345532)) (node (node (lf 11208532131) (lf 8412634126500250615852) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969377509408) (lf 1135039055815180400) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9003074085041039229092) (lf 693636812161368086) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162407))) (node (node (node (lf 598033) (lf 3309929) (lf 598033) (lf 598033)) (node (lf 24741897609229) (lf 8265060181606887161914) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1022431475360464928) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 1153040262600785952) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 1144016568389681157) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 1026932873280389196) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 140752723689542) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 1153040264211398712) (lf 8121131109) (lf 8121131109))) (node (node (lf 120409073868939) (lf 1144037459715145824) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 1135024762164019286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 745559) (lf 1153018271159943182) (lf 745559) (lf 745559)) (lf 1148555360443678910)) (node (node (lf 125905424130211) (lf 8412697176895033917484) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926681079912863791333380) (lf 1022431474018287628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 1153022669743390742) (lf 66528037642343) (lf 66528037642343)) (lf 3424565))) (node (node (node (lf 1646761) (lf 3252619) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 8855401027962940342330) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 1022420480646676518) (lf 61028331806735) (lf 61028331806735)) (node (lf 2089199) (lf 1153018272770555942) (lf 2089199) (lf 2089199))) (node (node (lf 14161240211) (lf 1144026463994478597) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 1135024762163740750) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 7231790286609372577804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 936852082760745020) (lf 8121147479) (lf 8121147479))) (node (node (lf 103364831641740) (lf 1144046255204073477) (lf 103364831641740) (lf 103364831641740)) (node (lf 103916399665325) (lf 9371981937213971415130) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555800609) (lf 6493929535256949604372) (lf 53332555800609) (lf 53332555800609)) (lf 3514795)) (node (node (lf 11342766243) (lf 7896044232040197341236) (lf 11342766243) (lf 11342766243)) (node (lf 963880284776317062) (lf 1022431474152505358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1080992019110461608) (lf 1153009475872096282) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1144013269854961716) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 140752723279892) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 738678305993293856) (lf 1941675) (lf 1941675))) (node (node (lf 11610988683) (lf 3441023) (lf 11610988683) (lf 11610988683)) (node (lf 3288702993) (lf 9372080998813587701818) (lf 3288702993) (lf 3288702993)) (node (lf 1080987069898653896) (lf 101161714286648) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9445818464107209818288) (lf 7674701315354766327856) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3825410069) (lf 138547391594574) (lf 3825410069) (lf 3825410069)) (node (lf 12819259559) (lf 1135033558256894030) (lf 12819259559) (lf 12819259559)) (node (lf 104576584816600607743361050) (lf 1153024868095590412) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1024123) (lf 972886377337913414) (lf 1024123) (lf 1024123))) (node (node (lf 1318945) (lf 9371756731943835041836) (lf 1318945) (lf 1318945)) (node (lf 4228358193) (lf 9298194966416557129828) (lf 4228358193) (lf 4228358193)) (node (lf 1859779) (lf 7969840197942238478356) (lf 1859779) (lf 1859779)) (lf 3293461))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 9371954894725486215220) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 1022435873004388378) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 7674692299359418548256) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 98964972617780) (lf 5435957261) (lf 5435957261)) (node (lf 3959840803) (lf 8486484170782192386124) (lf 3959840803) (lf 3959840803)) (node (lf 6241804309) (lf 140752723623998) (lf 6241804309) (lf 6241804309)) (node (lf 2007251) (lf 7674692312553558081592) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 1080983764853276679) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 9298167937122211463254) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510305367) (lf 1153003977508569102) (lf 6510305367) (lf 6510305367)) (lf 141304224653501)) (node (node (lf 1351717) (lf 963864884029276204) (lf 1351717) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 1022395190134030348) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 65427989127207) (lf 7010483406417541988374) (lf 65427989127207) (lf 65427989127207)) (lf 3309863))) (node (node (node (lf 1253511) (lf 3457387) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 9371864826031473524794) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697860) (lf 140752723378208) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 792723700545093668) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 112159112151116) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 9371981929517390020684) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839052823) (lf 140752723771472) (lf 5839052823) (lf 5839052823)) (node (lf 1024117) (lf 7305766440476973973564) (lf 1024117) (lf 1024117))) (node (node (lf 12684894363) (lf 1135032459483644004) (lf 12684894363) (lf 12684894363)) (node (lf 9224227823600260169882) (lf 8486511200076538052698) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523538511) (lf 1153024868229808142) (lf 8523538511) (lf 8523538511)) (lf 141304224686305)) (node (node (lf 99517413531813) (lf 9371927868729675431980) (lf 99517413531813) (lf 99517413531813)) (node (lf 918844288368394372) (lf 1022398488803180558) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227497) (lf 855766398747000854) (lf 62129454227497) (lf 62129454227497)) (lf 3178809))) (node (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (node (lf 11879669903) (lf 8265123232001670463546) (lf 11879669903) (lf 11879669903)) (node (lf 53331750412365) (lf 1022435873809694758) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 1153024869840420902) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3556974613) (lf 117656670355534) (lf 3556974613) (lf 3556974613)) (node (lf 134702859460773) (lf 1035947767908483150) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288983) (lf 7010483400919983849484) (lf 6510288983) (lf 6510288983)) (node (lf 13798732086666477748310) (lf 1153040264479834172) (lf 13798732086666477748310) (lf 13798732086666477748310))) (node (node (lf 270363) (lf 139646433427461) (lf 270363) (lf 270363)) (node (lf 16980091067) (lf 1144034160576233562) (lf 16980091067) (lf 16980091067)) (node (lf 141302345441489) (lf 1153006176934510612) (lf 141302345441489) (lf 141302345441489)) (lf 3211529)) (node (node (lf 1368227) (lf 9297996781644673400884) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 1044959917650018318) (lf 1646665) (lf 1646665)) (node (lf 1080992018976014504) (lf 1153018271965249562) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3178841) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 9298122882434240004148) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 1022424877619511318) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 6936768493214165762080) (lf 1958059) (lf 1958059))) (node (node (lf 13758734477) (lf 810742494416699397) (lf 13758734477) (lf 13758734477)) (node (lf 11216124826914660876304) (lf 1026932871938031692) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080987069898621072) (lf 140752723574840) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 958547) (lf 7674728336952530599984) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 139646433083399) (lf 5973155865) (lf 5973155865)) (node (lf 855785096216887446) (lf 1144046255204073550) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 137453651968154) (lf 140746884349964) (lf 137453651968154) (lf 137453651968154)) (node (lf 2072827) (lf 140751447752784) (lf 2072827) (lf 2072827))) (node (node (lf 15100813465) (lf 8264979109117012951084) (lf 15100813465) (lf 15100813465)) (node (lf 4228259873) (lf 1135032458745413732) (lf 4228259873) (lf 4228259873)) (node (lf 57731139018789) (lf 1153029266679037972) (lf 57731139018789) (lf 57731139018789)) (lf 3326231))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 1532075) (lf 9371972909123995729972) (lf 1532075) (lf 1532075)) (node (lf 44535388921869) (lf 1022407286104293408) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389500973) (lf 7674701306558673305632) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 981883680853491719) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 9371927886321861476428) (lf 12550840499) (lf 12550840499)) (node (lf 5973254165) (lf 124807723843652) (lf 5973254165) (lf 5973254165)) (node (lf 2023603) (lf 7674701319752812838968) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707987) (lf 1144034160575987719) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 1026938370838528086) (lf 1531963) (lf 1531963)) (node (lf 6510272591) (lf 693632414114856974) (lf 6510272591) (lf 6510272591)) (lf 1153060609606910140)) (node (node (lf 55528894308389) (lf 94566053691436) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 1022407284762116108) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 747680007689912342) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440941))) (node (node (node (lf 1253509) (lf 3441009) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 1035930175722340410) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062962225558880396) (lf 1022420480512458788) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735143) (lf 7231970443788607258660) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 1008918475777507404) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1144026463994839116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 140752723837016) (lf 135804250415303) (lf 135804250415303)) (node (lf 958517) (lf 8560145037491505184828) (lf 958517) (lf 958517))) (node (node (lf 10805747853) (lf 1144039658738401380) (lf 10805747853) (lf 10805747853)) (node (lf 8389107771) (lf 8486529214475047567450) (lf 8389107771) (lf 8389107771)) (node (lf 1843297) (lf 891790797719519246) (lf 1843297) (lf 1843297)) (lf 141304291786976)) (node (node (lf 8412490009117514285188) (lf 9371972904725949218860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878649892996) (lf 1022407284896333838) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807456308923179341512744) (lf 1153035863883120662) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440955))) (node (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 16040583345) (lf 9371927876426256826426) (lf 16040583345) (lf 16040583345)) (node (lf 62128917192781) (lf 1022420481317765168) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363537) (lf 7231952435987167510576) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 810731505810817156) (lf 119855693643854) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 1144034160575987790) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120901657) (lf 7010501415318493364236) (lf 8120901657) (lf 8120901657)) (node (lf 16577781975) (lf 1153035866567475262) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128783) (lf 1144052852273938437) (lf 4228128783) (lf 4228128783)) (node (lf 16980091053) (lf 9298185957018279116896) (lf 16980091053) (lf 16980091053)) (node (lf 140752589619408) (lf 738671708923527188) (lf 140752589619408) (lf 140752589619408)) (lf 3326217)) (node (node (lf 1384489) (lf 8265060178308352278580) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 1022405086275698708) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 1153024869035114522) (lf 893003) (lf 893003)) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 963869282075787316) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 1022420479438716948) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 1153035864151556122) (lf 811051) (lf 811051))) (node (node (lf 13624369291) (lf 3441021) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176731369638) (lf 9371954898024021098554) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085556937) (lf 124806381666352) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419314385) (lf 7010609521500759752752) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 963853893275631750) (lf 125353251864654) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416606359) (lf 1144037459110920270) (lf 12416606359) (lf 12416606359)) (node (lf 1008925627905540248) (lf 7969786150348663422988) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66528440164409) (lf 1153035866970128452) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 221207) (lf 7527082324569524437036) (lf 221207) (lf 221207)) (node (lf 1040447) (lf 9371981940512506298464) (lf 1040447) (lf 1040447)) (node (lf 1859683) (lf 792714904452071444) (lf 1859683) (lf 1859683)) (lf 3293453))) (node (node (node (lf 172037) (lf 3391835) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 981883682867068980) (lf 1400875) (lf 1400875)) (node (lf 5302214723) (lf 140752723296278) (lf 5302214723) (lf 5302214723)) (node (lf 1663147) (lf 1153018272367902752) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 837764097616855084) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 1144026463994495052) (lf 16174686353) (lf 16174686353)) (node (lf 14698602707) (lf 1022435875286089788) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 936845485690978352) (lf 811091) (lf 811091))) (node (node (lf 10805780629) (lf 1035945571099918422) (lf 10805780629) (lf 10805780629)) (node (lf 1107989973884518550) (lf 8855419057754612645974) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8389369947) (lf 5682272792713718054926) (lf 8389369947) (lf 8389369947)) (lf 14020088513050675347548)) (node (node (lf 3422855203) (lf 9371783753541599313964) (lf 3422855203) (lf 3422855203)) (node (lf 1441185969646010416) (lf 1135033558257041510) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 134705812644005) (lf 1153049057888632852) (lf 134705812644005) (lf 134705812644005)) (lf 3227941))) (node (node (node (lf 598023) (lf 3408231) (lf 598023) (lf 598023)) (node (lf 26941055131685) (lf 9372080995515052818484) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 1022421579755667488) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177901) (lf 936836689597956128) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 102263507501114) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 9371954907919625748556) (lf 1466515) (lf 1466515)) (node (lf 12544308436063285182484) (lf 1022435875957178438) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 9224480056518695862450) (lf 936849883737489464) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698111115) (lf 1144037459110920197) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 1080981566367072342) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1040481) (lf 7231844330904412749838) (lf 1040481) (lf 1040481)) (lf 1153061709118619886)) (node (node (lf 88255274414894044227608580) (lf 9298122878036193493036) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5167980613) (lf 1022421578413490188) (lf 5167980613) (lf 5167980613)) (node (lf 1908841) (lf 792716003963699222) (lf 1908841) (lf 1908841)) (lf 3277107))) (node (node (node (lf 1646737) (lf 3391859) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 8265105217603160948794) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 124805576359972) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974511) (lf 1153025969217847332) (lf 1974511) (lf 1974511))) (node (node (lf 12013723795) (lf 112158239719431) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 1035945568885194830) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270019068102) (lf 5534662810227242549260) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023543) (lf 891816086486958140) (lf 2023543) (lf 2023543))) (node (node (lf 103364831690900) (lf 1144040758115811430) (lf 103364831690900) (lf 103364831690900)) (node (lf 8389107765) (lf 8855473103149164445786) (lf 8389107765) (lf 8389107765)) (node (lf 6510288929) (lf 140747018567694) (lf 6510288929) (lf 6510288929)) (lf 3260675)) (node (node (lf 1324080283297005574) (lf 9372080991117006307372) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 98531217821732469624815622) (lf 1022421578547707918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 6493974574551758274586) (lf 132506789388489) (lf 132506789388489)) (lf 3375425)))) (node (node (node (node (lf 548875) (lf 3260753) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 1080962874132250676) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1022435872601735188) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 6493992592248802672672) (lf 1941731) (lf 1941731))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176328683662) (lf 9371981919621785370682) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132505178579089) (lf 1022420481854636088) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464107210014928) (lf 8560136023695180660784) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3825410071) (lf 8926462030) (lf 3825410071) (lf 3825410071)) (node (lf 12416508055) (lf 1135032458745249870) (lf 12416508055) (lf 12416508055)) (node (lf 1794139) (lf 7010609501709550452748) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466033208) (lf 1153049061109858372) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 188431) (lf 8264952087519248678956) (lf 188431) (lf 188431)) (node (lf 17114325179) (lf 1144037459111116896) (lf 17114325179) (lf 17114325179)) (node (lf 811043) (lf 828743701471100948) (lf 811043) (lf 811043)) (lf 3178773))) (node (node (node (lf 1220741) (lf 3539291) (lf 1220741) (lf 1220741)) (node (lf 3959775243) (lf 8486511179185817124916) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 1022424877887946778) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 828750298540867616) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957263) (lf 1144008872278605868) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 9371909871923351961676) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 140754334220348) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 1044931877553274928) (lf 2023669) (lf 2023669))) (node (node (lf 14563942553) (lf 1144031962157006934) (lf 14563942553) (lf 14563942553)) (node (lf 8120639541) (lf 8412724221582542372950) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057741) (lf 7010438366023221690382) (lf 68725987057741) (lf 68725987057741)) (lf 114852565098911132447113276)) (node (node (lf 11476967587) (lf 918828890037256236) (lf 11476967587) (lf 11476967587)) (node (lf 1441184869865881632) (lf 1144046255204139120) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 8707908163813707907236) (lf 1153006177068728342) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211559))) (node (node (node (lf 598041) (lf 3359083) (lf 598041) (lf 598041)) (node (lf 33538393350181) (lf 8412634134196832010298) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 1022435873407041568) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 140748226527264) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027202705) (lf 1144016568860000314) (lf 14027202705) (lf 14027202705)) (node (lf 31339638579221) (lf 9371972922318135263308) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401671) (lf 1022435876628267088) (lf 5973401671) (lf 5973401671)) (node (lf 991349) (lf 1044936275599786040) (lf 991349) (lf 991349))) (node (node (lf 981886983751221386) (lf 1035953267547095140) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 1144031961552978006) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523571279) (lf 1153022669206519822) (lf 8523571279) (lf 8523571279)) (lf 141304359002353)) (node (node (lf 99517413499043) (lf 8855419034664868462636) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571876035) (lf 1022435872064864268) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500754985) (lf 7010609507207108591638) (lf 66527500754985) (lf 66527500754985)) (lf 3473717))) (node (node (node (lf 7379454317793767374980) (lf 3309943) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 963872582892437562) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302181903) (lf 1022424878693253158) (lf 5302181903) (lf 5302181903)) (node (lf 1974385) (lf 828753597075750950) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1144026464464650316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 1144031961552699470) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270018969750) (lf 5903633720499123699724) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523800679) (lf 8560226102284798001212) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214813719) (lf 1144046255673950320) (lf 2214813719) (lf 2214813719)) (node (lf 12685107381) (lf 9298239996915272777818) (lf 12685107381) (lf 12685107381)) (node (lf 53332555735073) (lf 1153003977911222292) (lf 53332555735073) (lf 53332555735073)) (lf 3547567)) (node (node (lf 11342766243) (lf 8043618184630142189620) (lf 11342766243) (lf 11342766243)) (node (lf 1035937878814244998) (lf 1022435872199081998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8855486620552901755048) (lf 747682206713167898) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 8265105214304626065460) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 140754333892628) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 1153011675298037792) (lf 1958115) (lf 1958115))) (node (node (lf 13758472331) (lf 3473791) (lf 13758472331) (lf 13758472331)) (node (lf 7583703085) (lf 963882476215320652) (lf 7583703085) (lf 7583703085)) (node (lf 1008921229187940496) (lf 124806918537272) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9445818464106941382832) (lf 7969849220534656024624) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5972893717) (lf 138546787237895) (lf 5972893717) (lf 5972893717)) (node (lf 12819259543) (lf 1144040757645852750) (lf 12819259543) (lf 12819259543)) (node (lf 120410684874907) (lf 855760901188861964) (lf 120410684874907) (lf 120410684874907)) (node (lf 1040507) (lf 140750776664134) (lf 1040507) (lf 1040507))) (node (node (lf 270361) (lf 837764093925867564) (lf 270361) (lf 270361)) (node (lf 4228358177) (lf 9371981942711529554020) (lf 4228358177) (lf 4228358177)) (node (lf 1859747) (lf 846758099980615700) (lf 1859747) (lf 1859747)) (lf 3162391))) (node (node (node (lf 122887) (lf 3514795) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 8486529193584326639668) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 124804905271322) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 7969840204539308245024) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 963869282075574277) (lf 3288604689) (lf 3288604689)) (node (lf 3959840787) (lf 8855419052257054507084) (lf 3959840787) (lf 3959840787)) (node (lf 5570600981) (lf 1022425980218163268) (lf 5570600981) (lf 5570600981)) (node (lf 2007219) (lf 7969840217733447778360) (lf 2007219) (lf 2007219))) (node (node (lf 3959644179) (lf 1135026961925505114) (lf 3959644179) (lf 3959644179)) (node (lf 12416622761) (lf 9371954913417183887446) (lf 12416622761) (lf 12416622761)) (node (lf 6510305359) (lf 5903651735997144842254) (lf 6510305359) (lf 6510305359)) (lf 1153060609606975724)) (node (node (lf 29140078338083) (lf 981879282807193644) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277955) (lf 1022399588180606988) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 7231844335302459260950) (lf 57731273252903) (lf 57731273252903)) (lf 3162411))) (node (node (node (lf 1384583) (lf 3285391) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 981886979388588090) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936861435992506508) (lf 140754333990944) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211047) (lf 828752497564123172) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 963882479503720524) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 1080976068808933452) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511405016791359471638) (lf 124809066020952) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566517) (lf 7674701321951836094524) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094669) (lf 1144039658134208517) (lf 10403094669) (lf 10403094669)) (node (lf 1548349) (lf 8855446081551400173658) (lf 1548349) (lf 1548349)) (node (lf 712783) (lf 855762000700489742) (lf 712783) (lf 712783)) (lf 141304291885296)) (node (node (lf 125906229469349) (lf 8855446056262632734764) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 1022399588314824718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 1153025968278323222) (lf 66527500738633) (lf 66527500738633)) (lf 3277113))) (node (node (node (lf 1812062219) (lf 3449251) (lf 1812062219) (lf 1812062219)) (node (lf 12819243175) (lf 8412697184591615311930) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434573) (lf 124805710577702) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992432) (lf 7674728331454972461094) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 117653516173319) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702859460757) (lf 1080983764853276750) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901719) (lf 720652912367501324) (lf 8120901719) (lf 8120901719)) (node (lf 17114783975) (lf 1044938474623041596) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214780943) (lf 139646903238776) (lf 2214780943) (lf 2214780943)) (node (lf 12685058221) (lf 9372081016405773746266) (lf 12685058221) (lf 12685058221)) (node (lf 123709622460577) (lf 6493974571253223391252) (lf 123709622460577) (lf 123709622460577)) (lf 3227913)) (node (node (lf 15503515811) (lf 9371783757939645825076) (lf 15503515811) (lf 15503515811)) (node (lf 4899528773) (lf 140752723230734) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 6936804518712649908250) (lf 909421) (lf 909421)) (lf 3293509)))) (node (node (node (node (lf 1597587) (lf 3211609) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 9371909858729212428340) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 1022425977131155478) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859787) (lf 7010555469509138186272) (lf 1859787) (lf 1859787))) (node (node (lf 7527046280383705464964) (lf 810742499852582956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686313) (lf 1035940071326990412) (lf 11879686313) (lf 11879686313)) (node (lf 8855446076609772716176) (lf 1130507972691607612) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958515) (lf 882802290162434096) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 139647037456462) (lf 10268893333) (lf 10268893333)) (node (lf 1107989974287270054) (lf 138546787582030) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1126020317460381850) (lf 5534689832924518449166) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089211) (lf 1153049061915164752) (lf 2089211) (lf 2089211))) (node (node (lf 15100813457) (lf 8412553061706957799468) (lf 15100813457) (lf 15100813457)) (node (lf 4094107697) (lf 1144039658134372452) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076773038304280644) (lf 936830092528189460) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359011))) (node (node (node (lf 1171591) (lf 3457381) (lf 1171591) (lf 1171591)) (node (lf 1400971) (lf 8855473082258443518004) (lf 1400971) (lf 1400971)) (node (lf 51132727140421) (lf 1022408385615937568) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315497005) (lf 855771896305139744) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715087) (lf 1144013269854748677) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 8412724216084984234060) (lf 12148170915) (lf 12148170915)) (node (lf 7852499013) (lf 1044959921273897028) (lf 7852499013) (lf 7852499013)) (node (lf 2056419) (lf 855785090444673080) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707979) (lf 1144034161180262490) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638710399003) (lf 9371972927815693402198) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523620439) (lf 1153006176531857422) (lf 8523620439) (lf 8523620439)) (lf 1139548161054703804)) (node (node (lf 55528894341157) (lf 1144008871808450604) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1022408384273760268) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 6789194535126662774806) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457325))) (node (node (node (lf 1384581) (lf 3457393) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 1080966172667134010) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027648652) (lf 1022424878559035428) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449927759) (lf 7674692301558441803812) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 1026932874152804428) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 9372081008709192351820) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 127558583386204) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 1153025970828460092) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684894357) (lf 1080990363466727526) (lf 12684894357) (lf 12684894357)) (node (lf 33539064504365) (lf 8855464095949909688410) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321753) (lf 1153030365788028942) (lf 6510321753) (lf 6510321753)) (lf 141304157569248)) (node (node (lf 8412526037914533249156) (lf 1035922480349102124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 1022408384407977998) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 972859989058846742) (lf 132506789404901) (lf 132506789404901)) (lf 3473723))) (node (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 16040468623) (lf 8412724206189379584058) (lf 16040468623) (lf 16040468623)) (node (lf 62127843418129) (lf 1130507971886301232) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347177) (lf 7969822198936891752496) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 119852807864327) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1026943867054456910) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297584074776) (lf 747674510131773452) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023655) (lf 1153040264614051902) (lf 2023655) (lf 2023655))) (node (node (lf 270351) (lf 1144052852743716988) (lf 270351) (lf 270351)) (node (lf 1135011022429913260) (lf 9371972933313251541088) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709555343520) (lf 1153012774004375572) (lf 123709555343520) (lf 123709555343520)) (lf 3178765)) (node (node (lf 2751782949) (lf 8412634130898297126964) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 1022407285298987028) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 855768597770256410) (lf 892971) (lf 892971)) (lf 3342663))))) (node (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (node (lf 3825541157) (lf 981883680853704756) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 1022424877485293588) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 1153040262198132762) (lf 614443) (lf 614443))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071953479747289230) (lf 8486529196882861523002) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132505178579145) (lf 1044959919931719728) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314353) (lf 7674692308155511570480) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1253401) (lf 126450682937351) (lf 1253401) (lf 1253401)) (node (lf 12819308711) (lf 1035953265466703950) (lf 12819308711) (lf 12819308711)) (node (lf 123159866687640) (lf 792710506405560332) (lf 123159866687640) (lf 123159866687640)) (node (lf 66527500640313) (lf 1153040265016705092) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 221199) (lf 810742496161595436) (lf 221199) (lf 221199)) (node (lf 8523341883) (lf 9298240000213807661152) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 1153018271562596372) (lf 827491) (lf 827491)) (lf 3326221))) (node (node (node (lf 303109) (lf 3440987) (lf 303109) (lf 303109)) (node (lf 3020251171) (lf 9298140896832749518900) (lf 3020251171) (lf 3020251171)) (node (lf 6107553867) (lf 1022405086678351898) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 6936804522011184791584) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 1026915279751708677) (lf 1140973581) (lf 1140973581)) (node (lf 132503030833321) (lf 8265105227498765598796) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 124807186972732) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 1153035865627951152) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 1080981567373705302) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 981902374564741206) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 5903633721598635327502) (lf 68725718605901) (lf 68725718605901)) (lf 14020088513050675347516)) (node (node (lf 3422871587) (lf 918828887218683948) (lf 3422871587) (lf 3422871587)) (node (lf 1441185969646010400) (lf 1144040757646000230) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 128108474179749) (lf 5903651740395191353366) (lf 128108474179749) (lf 128108474179749)) (lf 3260709))) (node (node (node (lf 204817) (lf 3424615) (lf 204817) (lf 204817)) (node (lf 26941055131661) (lf 918836583800078394) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 1022424878290599968) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484325) (lf 1153035864554209312) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940557) (lf 1008908580038639674) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 8486529206778466173004) (lf 12550824099) (lf 12550824099)) (node (lf 12544308438262308438036) (lf 124807858061382) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2007157) (lf 1153035866164822072) (lf 2007157) (lf 2007157))) (node (node (lf 14698373275) (lf 1144037459580928096) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 9298239994716249522262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107619407) (lf 720654011879129102) (lf 6107619407) (lf 6107619407)) (lf 9445881521099734106302)) (node (node (lf 95119098552483) (lf 9371909854331165917228) (lf 95119098552483) (lf 95119098552483)) (node (lf 6778593349) (lf 1022424876948422668) (lf 6778593349) (lf 6778593349)) (node (lf 62129454243941) (lf 1153018271696814102) (lf 62129454243941) (lf 62129454243941)) (lf 3375413))) (node (node (node (lf 1384601) (lf 3424627) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 8412679170193105797178) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747535) (lf 1044959919126413348) (lf 7449747535) (lf 7449747535)) (node (lf 17114718439) (lf 1153040262869221412) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 112159246712908) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 1080981565829988430) (lf 103916265447573) (lf 103916265447573)) (node (lf 972895731106496662) (lf 5903597691702104670220) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523817079) (lf 1153030368875036732) (lf 8523817079) (lf 8523817079))) (node (node (lf 103364831690892) (lf 1144040757645852679) (lf 103364831690892) (lf 103364831690892)) (node (lf 8389107757) (lf 1035947769116541018) (lf 8389107757) (lf 8389107757)) (node (lf 6510223393) (lf 1153049057485979662) (lf 6510223393) (lf 6510223393)) (lf 3293443)) (node (node (lf 10847144904496058220550) (lf 7527109350565335220276) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821735768226848774) (lf 1022424877082640398) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789388457) (lf 7010483408616565243930) (lf 132506789388457) (lf 132506789388457)) (lf 3408193)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 98964100202548) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 124804502618132) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 6936714450018637217824) (lf 2056429) (lf 2056429))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450033) (lf 9372026955618059157562) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 1022424879901212728) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107210014896) (lf 1153024870511509552) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5972893719) (lf 9060679758) (lf 5972893719) (lf 5972893719)) (node (lf 16577405095) (lf 1144039658134208590) (lf 16577405095) (lf 16577405095)) (node (lf 6241869907) (lf 846753701934104588) (lf 6241869907) (lf 6241869907)) (node (lf 13872496543862660726840) (lf 936857580318883910) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 516119) (lf 8486313016404165951532) (lf 516119) (lf 516119)) (node (lf 2089151) (lf 9372081019704308629600) (lf 2089151) (lf 2089151)) (node (lf 1876195) (lf 7010609506107596963860) (lf 1876195) (lf 1876195)) (lf 3195157))) (node (node (node (lf 1351813) (lf 3244381) (lf 1351813) (lf 1351813)) (node (lf 10994520700901422022666) (lf 8855446060660679245876) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14698520779) (lf 1022425977399590938) (lf 14698520779) (lf 14698520779)) (node (lf 7584194637) (lf 1153022670414479392) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 1144008871808172039) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 8265123241897275113548) (lf 3959857203) (lf 3959857203)) (node (lf 5973368901) (lf 1022424880303865918) (lf 5973368901) (lf 5973368901)) (node (lf 2056437) (lf 140749300269104) (lf 2056437) (lf 2056437))) (node (node (lf 14564139161) (lf 1008926172358901850) (lf 14564139161) (lf 14564139161)) (node (lf 8120639529) (lf 8486511197877514797142) (lf 8120639529) (lf 8120639529)) (node (lf 8389369933) (lf 7231799294908138962958) (lf 8389369933) (lf 8389369933)) (lf 14020088509751603462204)) (node (node (lf 12013838499) (lf 9298077842039919706156) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 9372081028500401651824) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 6789122477532624715798) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227943))) (node (node (node (lf 598057) (lf 3391851) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 918836586618650682) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 124805307924512) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484269) (lf 1153049058693939232) (lf 16980484269) (lf 16980484269))) (node (node (lf 7674638256168252850316) (lf 1144016568389681159) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 8855473095452583051340) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401623) (lf 124808529150032) (lf 5973401623) (lf 5973401623)) (node (lf 8121131061) (lf 140749837140024) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805797013) (lf 1035953267681312868) (lf 10805797013) (lf 10805797013)) (node (lf 9224227824150620029098) (lf 9372081014206750490710) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 745551) (lf 7010609502809062080526) (lf 745551) (lf 745551)) (lf 141304359002337)) (node (node (lf 125905692565667) (lf 981879284820557868) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 124803965747212) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 846759199492243478) (lf 66528037642341) (lf 66528037642341)) (lf 3506485))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 11879669927) (lf 9298122885732774887482) (lf 11879669927) (lf 11879669927)) (node (lf 100949364581849158054887438) (lf 1022425978204897318) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129856716849) (lf 1153022670817132582) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 1144026463994478599) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 1008926169741606990) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108003719927611542) (lf 6493974566855176880140) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800663) (lf 1153035866433257532) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214813711) (lf 1144046255204073479) (lf 2214813711) (lf 2214813711)) (node (lf 139100906021045) (lf 9372026973210245202010) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287299617) (lf 5903651739295679725588) (lf 53332287299617) (lf 53332287299617)) (lf 3383707)) (node (node (lf 1384615) (lf 8264979113515059462196) (lf 1384615) (lf 1384615)) (node (lf 8486466154191170060422) (lf 124804099964942) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 6789194537325686030362) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3490133) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 8855401024664405458996) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 1022405086409916438) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 747685505248051232) (lf 2056431) (lf 2056431))) (node (node (lf 11611021453) (lf 3539327) (lf 11611021453) (lf 11611021453)) (node (lf 7583703081) (lf 981896874993238092) (lf 7583703081) (lf 7583703081)) (node (lf 1080978823225868432) (lf 101163324899384) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818463007429755056) (lf 855780692398161968) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3825475609) (lf 138547525812302) (lf 3825475609) (lf 3825475609)) (node (lf 12819161239) (lf 131949449314382) (lf 12819161239) (lf 12819161239)) (node (lf 137453652033738) (lf 1153029266142167052) (lf 137453652033738) (lf 137453652033738)) (node (lf 1007707) (lf 972891874896052304) (lf 1007707) (lf 1007707))) (node (node (lf 270353) (lf 7896044227642150830124) (lf 270353) (lf 270353)) (node (lf 4228325425) (lf 9298240002412830916708) (lf 4228325425) (lf 4228325425)) (node (lf 1876069) (lf 1153024868632461332) (lf 1876069) (lf 1876069)) (lf 3211543))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 11611234443) (lf 8855464075059188760628) (lf 11611234443) (lf 11611234443)) (node (lf 981896882577490058) (lf 137999044804634) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693613) (lf 846764697050382368) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 963869282075574279) (lf 5436088337) (lf 5436088337)) (node (lf 11289668610479358230546) (lf 981896877006602316) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 6241853509) (lf 1022431477776384068) (lf 6241853509) (lf 6241853509)) (node (lf 2023651) (lf 846777891189915704) (lf 2023651) (lf 2023651))) (node (node (lf 3959644171) (lf 1144034160575987717) (lf 3959644171) (lf 3959644171)) (node (lf 12416622745) (lf 8486529212276024311894) (lf 12416622745) (lf 12416622745)) (node (lf 8523620443) (lf 6493947546356924235790) (lf 8523620443) (lf 8523620443)) (lf 9445872513900345131196)) (node (node (lf 29140078370853) (lf 1008900880974069804) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624713411) (lf 1022401787203895308) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 720658409925640214) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375405))) (node (node (node (lf 1646727) (lf 3375473) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 1008908577555464250) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 1022413883442593828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 1153022670682914852) (lf 8523751535) (lf 8523751535))) (node (node (lf 3422724115) (lf 981896874993221637) (lf 3422724115) (lf 3422724115)) (node (lf 33538661720085) (lf 9298239989218691383372) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 1044959922616074328) (lf 119311441748167) (lf 119311441748167)) (node (lf 958565) (lf 7969849227131725791292) (lf 958565) (lf 958565))) (node (node (lf 12684845205) (lf 1144039658604183652) (lf 12684845205) (lf 12684845205)) (node (lf 4094124085) (lf 9298167939321234718810) (lf 4094124085) (lf 4094124085)) (node (lf 1040471) (lf 1153025967741452302) (lf 1040471) (lf 1040471)) (lf 141304291885280)) (node (node (lf 125906229502117) (lf 9298167914032467279916) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 1022401787338113038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738601) (lf 1153029266813255702) (lf 66527500738601) (lf 66527500738601)) (lf 3359035))) (node (node (node (lf 9597722763) (lf 3473785) (lf 9597722763) (lf 9597722763)) (node (lf 11879637135) (lf 8855419042361449857082) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192783) (lf 140752723427366) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 6936804530807277813808) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12147925139) (lf 117656804573262) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 119854821228622) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120967257) (lf 1153009474932572172) (lf 8120967257) (lf 8120967257)) (node (lf 17114783959) (lf 140750105575484) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228128791) (lf 139646433427463) (lf 4228128791) (lf 4228128791)) (node (lf 139100905971885) (lf 8486529217773582450784) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345441441) (lf 720657310414012436) (lf 141302345441441) (lf 141302345441441)) (lf 3260681)) (node (node (lf 15503515811) (lf 918833285265195060) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 1022399588717477908) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 7010609509406131847194) (lf 893027) (lf 893027)) (lf 3162439)))) (node (node (node (node (lf 1597603) (lf 3277145) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 8265123228703135580212) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 1022435872735952918) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 7231916398394055458848) (lf 1859755) (lf 1859755))) (node (node (lf 9961593089371192508422) (lf 810742494416699399) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686289) (lf 1080976068271784012) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1022424880169648188) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 1153029268558086192) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 1008923973201428566) (lf 10805780631) (lf 10805780631)) (node (lf 1107989974287270038) (lf 139646433427534) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510321755) (lf 5903624714399380570126) (lf 6510321755) (lf 6510321755)) (node (lf 2056411) (lf 140751984623704) (lf 2056411) (lf 2056411))) (node (node (lf 123156108083344) (lf 8855274919476792344620) (lf 123156108083344) (lf 123156108083344)) (node (lf 4094107681) (lf 9372081021903331885156) (lf 4094107681) (lf 4094107681)) (node (lf 107598678076773038304280612) (lf 1153035863748902932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424547))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 9371981916323250487348) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1022413883174158368) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 1153025968949411872) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456911) (lf 1144013270325116980) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 8855446073854818779212) (lf 12148170899) (lf 12148170899)) (node (lf 6241689621) (lf 140752723673156) (lf 6241689621) (lf 6241689621)) (node (lf 1859795) (lf 1153025970560024632) (lf 1859795) (lf 1859795))) (node (node (lf 12550627475) (lf 1026943869403299936) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487963) (lf 8855473100950141190230) (lf 33539064487963) (lf 33539064487963)) (node (lf 794711) (lf 6789122473134578204686) (lf 794711) (lf 794711)) (lf 2089087)) (node (node (lf 88253503491431971867082756) (lf 8265105209906579554348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 1022413881831981068) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 7010555464011580047382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522861))) (node (node (node (lf 1646725) (lf 3482023) (lf 1646725) (lf 1646725)) (node (lf 103915728511117) (lf 102262635085882) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 1022425978070679588) (lf 5436465227) (lf 5436465227)) (node (lf 8523735119) (lf 846766896073637924) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 1026932871938015239) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 981902372551442510) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415255) (lf 17181728860) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 7969876248729490063420) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684894349) (lf 126452897874022) (lf 12684894349) (lf 12684894349)) (node (lf 68723570860085) (lf 1026940569861783642) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321745) (lf 936826793993306126) (lf 6510321745) (lf 6510321745)) (lf 3162371)) (node (node (lf 8412526040113556504708) (lf 9371981911925203976236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 1022413881966198798) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608659625) (lf 1153040261929697302) (lf 128108608659625) (lf 128108608659625)) (lf 3506491))) (node (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (node (lf 16040386703) (lf 8486511182484352008250) (lf 16040386703) (lf 16040386703)) (node (lf 101553310987325458780586000) (lf 1022424879364341808) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419347153) (lf 828759094633889840) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10256777027746147745798) (lf 119855827861582) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857884217955877012) (lf 1080987063388209230) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 7010555458514021908492) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023639) (lf 140750239793214) (lf 2023639) (lf 2023639))) (node (node (lf 516129) (lf 1144052852273938439) (lf 516129) (lf 516129)) (node (lf 1564735) (lf 8855473106447699329120) (lf 1564735) (lf 1564735)) (node (lf 140752589619360) (lf 6789194534027151147028) (lf 140752589619360) (lf 140752589619360)) (lf 3195149)) (node (node (lf 3288670247) (lf 8855355988668131672116) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1022408384810631188) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 1153025968546758682) (lf 909411) (lf 909411)) (lf 3375437))))))
set_option maxRecDepth 524288 in
private def p31256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc0ef43d580620f521e9c03107a50f6601883d887af00c41eb43db80620f6a1a7c721069d0d4639083509e8b1c4c7a245ad8b1e16b22d7c58f0b5d1cf638d873c8e771c6c39d47378e361cda39ac71b0e69416e01e905aa0a31c4c82850398c8a40e27eac71f1fa91d7e3af8010a0cb0204313506380a203d43c78772877b359c0b78e0a84830fbc2c983bd0d8908fe30f8241047e1b14830c4a709520082043c61f0c3a021c7d3505f9c723ae41d18e8ea0bb05ac0b280790139416e060905887770eec1f650598102028a82bc23b07120a2282ac03d00820a1a575c5590aae2baa829c637037a0952828c7170e2a2dd2827c03f00820c9281ecde91b6e06046a347e18fc21fbc81e488d9e5e20da3ebc71311191dbe3b787d6a09b1b4431985870e2620dc3e3887f0b420b7425f872ca0971b4431987278e261c9a452c36706b62292824c52718c9411e3e687bd90be1ef2822c02b0062122422e50438332314a7bfc02d005e301462d82d519191ca63898728911b1c9c7bf888c900b217c4025041870a3ede3898fb70e4d135e26b86c4a07f0abc16c503d912e3ed281dc2d9107b20f442f87cca07300ac01782a10462099a81bc83b10ea1eea80fc051203e024281ac66504760e2414650338cc21702818c4990fc940be42f883ca05b196c2db477590d61dd4028502b890240068008050a0531b44319858705fa0bec0d983550b3e1c9c813c83b10ea2212812c12100d91e5643d8794a01b04ac806486591062194355478f90fa1e3a811c99306be2692810c0510116407e3bf8772a03b134c23688f6a03714bc5575019a03214cc29a853715d9406680c8b050a8e2cd280cc5490a9a2b82591caef0aa62c8a80bcb2b0a762bea2a0c53d0a822b7a80ad0150a3e148c561501596ae14a455c5013892201b27fdc6d910cf21d443386aa8f93220c3e4478990f61e22594d0131ff62ca2809c5490aa62be2808c8090eff21f43bf500f825a4036064806ca017032c0365009812e09a2803c5490a9a2b8a802c05103821e8c3b9500380a2120c800c77510d6202a3d2c86b0f493ffe4ab895b00d93cc679883a49ffb04bc0364ffb8a9a2baa7fcc22906c20d227fbc2a11feb19941444ff3894a0ef41f54ff1840a06fa7f7cfd50a3a189c25684ab046e3fb611980208593054c71e42c785920b1c7d6482d8fc21fbc4164feb845208ac0df4fe98192067a40cc87510313f9e3f787e09fcb195c7f2484990be2122446c88d0fae1d0638a87410d460d127f2c71507061d027f1c49910fd3f8633a828f05093d5e38c838102723f6c1a386071ead3f7e066849d1fbb01ac1554fdb87023cca7ecc3730e421cea7ebc1f9050d3f5630e86bf0a393f4e1ef85b69fa302fc0514fcf8bd63f3610f83389f5f10540364f2b8e423cac1a88f2d058e0b247d747778eee0142795c7210c4a08fc1208f2a8e931c841c687488edf1dbc3db485390a618227e5c6630e893f2633282849f133e2439c4fa58e263e927e3c6f70e89220639081470a36146431286c306a51da63b488809f8b11d433b4fc38476189a7e0c23b06e23efe328809b04d1208e447882290670ea43b5c88111061f9a283c76b1065140e28180690a0d3ef650c8555141d3eee390838d0e9513b637f832489cf13b435c84e69f731c543928fb79f223ed638a86ed0cb61d027d9c2210bdd16f62c485bc9f6318e4397c6d30e5d21363b7884d0c1120ae3b5882a904b220c4124faf886a3eba0a4c08502923ebe21980209f5b10c421680209f570a5433a4fa98b8e16e2423c84711253e9e2c9859500413e9636987269003217c4004fa38c9a1cea7d0c6751f3f220444188589f3b3cbc42b4f9b8cae3e6638a87409f2f0a5433b4f958b1e1b7432385aa9f27026c1334f919efe2232423c875108d213e42786089f1f153c5074f8d88e219da7c5c09b04d53e2635985168c2f186430b85169f0f04bc19c4f8594863e0e2ac8a0e9f03208c7bfc88f10fd3df606d80fa8fab01443ea877790aa1dda7bdc3b507d93de6018807d089a0272180c02f042206ac0ee42f785ee1ad418040e1894a146206fc0e101be1b127bbc2bb069d3dd637f81049e531bf47944f73805a049c0364f718356076a7b6c0431ed93dbe7b486270e3e05327b6c3bb07d53dae204840b08a53da639082350c4d3d9e020821500d93d9611886511ec710bc3134f618086103c0364f5f9c9e19c47234f5d829e054c17f4f5b82b6057c17f47a390fa1e8a001c12b033d00060068003000201441f087710fef21ec3fb4f59890a01b27abc6a90a253d5638d86470dba1cda7a9c41900d93d467a7872d10fe1dbc3eb8863068a18143554f4f8bee17f4355834510ce21d43ed4f4d80c2141224cc88f0fad124e249806509313d2e7688d0d087e3b5279fc5870db218dc79f45a98b1e16a27a4c6ff0d893d1e0d9828f04a91fb638f842f0a391db63b687ec8e571cac2fe83449e8b1b5431d83690e4d3cf61a3869d1e793d0e44887d991061f627a0c5871e7f06f42d04f3d869217f43934f3b882a17c279cc5c50e15213e441884e9e6f1b2431c87269e6b1b3c196870c9e671c5c09c83489e631f94797c88f11193cb628e86c306a13cae28e84ab095a0082794c5910cd207e42e14f2787760fc2792c6f90e9517ae0308067055517a62f4806b0bd5) (ReplayFast.packedGroup 6 0x3d4004808aa2b71374082515986220c1436251578f3e1e128aac3f30a15454e2d383d6a2a31e7c3c9514f80e2027a8a6c0770176028a3a0cf2f09321d028a5c7e70fca1f647978740a2931b0435b8320a28f1c6434f880f0fba22543a0469f8d3e1a9c8a2cf991e873d0c1a25143843207727d0cfa10e49450617d82ff227f086c0ed513d8da614ac3944faf8192000a4f9c0311f5d26464f98359132144ee1b18357134544e603b809c96a714ac2928b52a26f1fc4385513593360d9c54151338d961b9c385887710de40bc797859d226317d47cc512f8ef621ba896d0270b3944ae1858307206544a609382e7067131ce6628c730b6a335a893c79f0ee54496031806106713e9631d8fa4a2471b3436d8a429097418427448478dda3ed4423884aa2431fc4449511f834206fa88ec25d03b5446e1b3835b06ca260a88cc0310056115a883c2c1220d445e3e582daa22b08ec87151138d921ca2835c6d320d5444631a90e8a21f03d404587830f2144361578357068d441e1c49106a217108c224510981c60412883c23b06a5441611a8371069d440e1ad885ca20306cc2cf50ff883617ca87ec1bd0db2167a87dc6d30e5143e637c866b0e8943de0f98faca1eb08c413450f384620a22878c6e10d8943be1188626a1db04e41a550eb837a0b627ddc66b1f7543a61e485a0a1cf075c17f50a986da0aec85450e58da61c92871c36d1eed27fe4ff8473141941be370906e847f08fc1a850e18df61b1286fc64921bb1b842d450d38daa18ec86950db80ee008286cc4f50981435e0eb85aaa1ab1bec2e050d386d21cb2868c77b10fd433e03580670a1543363128268a1971f4435550c98b8a16aa863c12d0a1601940cf50c580c21272861c2bb05f5430637b874aa0f70dc483d50bf8cd61d2a85ec1d70c9616ba85dc5fb0e4942e61b7873c9e57051c79550b7885e426a85ac1470fd942ce32790b186f61cf2857c35904520d22856c4a1098142ae15d86c4a15308ec1a850a78c661b4439250a5846a3dda851c1cd04c942862178516a13f0ee41e9509d8112096284dc6510136116284cc63b06ce1c9a84bc7ef101542562788708a1273e443935091835e0762847c3b507d542363938fe3068d422e4008814a11306742c1508782da3752842c0e31ee9420e42a8709101a21ba814c647205142063b48870a0ff04bc285507d8d961724385507b846a0d4283cc2230be141de1b68350a0eb1dcc3d481e4a0e708ec1a750718b92220e31a8882a0df075c17c506d9f021cb2835c63b0e5940b607f87950ec940a636e85a8a03f01fc051500d8c221cd27fcc66b1f8d3fc636e86470e693fbe2ce8feb8982204c41f4fd38c721c927c5c64d0e693e2630c87449ea335240bb8d329e9f08640f04f3d844217b2796c6cd09ee1c22447c4a50a2d220e1e4859c90fb18cc396487b844217c243ac5c90e1121ce3af876490db13d4384486b8046407a434c7132051218e38f8fee90bf1c4c7a8472b8e261caa2fcc5f91e9d21763898f3c90ab1bc47e948538e3e3e22428c7211e59212e2c4902c9087087c806483b804e3faa41cc7191ff120d60138ff0906319447c545bb8b1216ea1a4c719069116762c3859c81eb009407a45b78b1216da0e0c0270381070e01381c2837f009c0df43cb80520f2a047c023011d022e011808a811b008c04640918046024207fc03701fd027e01a809e83cf00e40f341e5807207920e2c027038907a601c81e887c700ec1f143e580760f921f0c03b07c10f9e01d83e68b7316242dc47b991061ee2408c8831021205e44188388ef7223c3bd4779911e1de2406c88f1085004642a80108f6321543d847a790aa1e9a3c1c8550f051fe642a880c8ec721ac3b147f390d61fca3d7c86b0f5d1fbe43587f88fa31fbc3e847bf8fde1efa1d9c8350765204e41a8816900720d4401480f90be214a3fec85f10b906a643a81a88fe321d443947cb90ea1f2a3f1c87510251f1643a883a8f871f8c40747b58fc61ff2379c8310de51ece418884a8f5720c43e147a990621eca3cfc8310f511d8643e8760845f21ec117475f90f61d7a3cec87b0f551bce43686f28d5721a4355477b90c61aaa304c8510c110ece3f883b2856f1f1415b422f8f6a08ba0d4c79f03511de63ce81a880a31dec02847738ef201423b8c77300a11d963b8805080231d9400847678ece00423b1c76300211d863b08010a0d30f2431a86d7089202241359067836616827d4c6550b123ea21a2c71906890d1e38c834686971c641a547258e261c92396c7130e593cde3898f368a271c5c289459f8b0e167a2d0c5870b410eee02183baa0b300f482c4fd1807a3f42819c5912065411632190449fe7010c7f94ff784623fda7e5c71d1f951d2633587489f8f1c747e34f75807e3dd27bec02d1ef93dee0218f7a9f471c6c7d140e18e3e03827bbc7211eed3dc61088f7087df010c1f743f180860fc21f6c04307d90fae02183ea9e4f010c79347478e3a1d1a3a2c71d0e891d2e38e874a9e4b1c7479241db805e076a28dc71f0a35146638f851886a71c841a945178e3e145a28ec71f0a391ce638d8738836316540d845c38b22170a082c03f0209028e01e80a2813b00ac04e40fb805a03ea2d5c58f0b5517062c885c08b7f16442df41d9805e07620f0c02f03c1077601781dc83bf)) (q (ReplayFast.packedGroup 6 0x13d4841528b8c86088434489f308a50036945846300194ade3bf9296a2c318fc2d540eb81d6458295ac441256301c495852b380ce018c0cf52b1814e023294ac46325294abe01483fd0eed4ab620b806ca55710e404652a98cda124a953c0c1014509b620d92a684c7098c309826c8f3703fc3cd83e4a54f04b480d52a58b4e17ba951c12f25194a8620a83d6a53f02f4051520783b2481c0ee529d881e0faa878c2b921e10f8600e83af020a132c1f0529b876a10241e95299816610fc046529780e60232006c80b10121fbc3bf800d252b0fdc1f0529381ca0412948c31506321b12947c0db02090c0e18583030d894a361118338801b0034046516b807645aa176c2ed05c21b12945c3f708c611fa8aec77f22b94a2603080650a15481620b9204a477088c2f7407d81f60b8c17786c480f701ec03e8626a403169c1ea5153882a454a108c2112401455e322923aa03700ac061806c8e831b2439346bb870608a43a0437786ee1aea80ad157202a14ac80d51578a4a405213ec27304fa189a047c08f22ae447a943c0d505aa03d23c9c4150f254a160d09283807241d2940c7a903cd49fe033806b07ae007407d4f4d80ca3d3293ec223043616aa93dc49b092a423e321845a9ea710248474c09819a3d4a5ffcbff0b6a302293cc4d1184531e663c8c7b0746323263cc39f074231e293bc07f1f4d49ce30f9272a4eb00fc020914897d702a45f5527384d645cc13452718ce2312a858c64f0d6242c2937c27917cd49b6097926b882e142a56ac59124d60f2456a8ad18b8e2b42935c5cf0b920f24567525fa4be32f41fe8cd0a4d30b5c88f52678d0e17a2932c02f005609aa931c073011545ce2c7859522852d16094850a9677163c2c88b4522e62cea5fed263180a0b445fe526385a60b5462d5127a24e0712930c029004e317292fc405080232da92ec0af016e2f2a92dc7750ee21e048aec78f22b949661758b7ea4af33442b78cd6a4ab00e401a8bdca4a719c43d5525180d201ac19c4b418b1e164459b8b410b9e2cfa8c9c62b2325493e2bc8734947b28dc2e48a3ca437163c2c882230bde01a419c4b7f8b1e165490d4b7996f22ddc2e78b7e96f317242e58b78a49b12643e3524b8b36311a924c121248f1adc35f85910b260fb4275524599c6490e66d8707193548be9208c4f245e3132920d2410ade15b466a5241999e15ac666523f8b1e165410e81dc9fdf18d41e48feea47b32fc25d8cdaa4770aa434952398b1e164c1eb52378fb20d1291ac327074948ce66d8cd30ade314a918c41107a948be2b48c4aa42b00b490a522d88220f5a915cc990746321a914cc590b36323a913cc4f192a0e8c6425223825e01b410f9222a44b0c0414252238436099a910c0c70929487e3ce8764a43b1564570521b84360772591c73f20322c8a90ccc4118760b545fd4c8998a6326c1d18c88a42f0a84347521581ba01e47d3521388321a24908c0cd0935483e1bd920d8dba1cf2905c14502820082904c6570dce3e6286bc6e121ad481e32585a89ac712ec6b1520581961252901c3b507ad138e09184dd081a1422270c4e109c61b127bec11d1ef948060d581d8a3ff16bc10e85a8a3fb19241e785aea3f7194413551a78d96469a8fcc42f0a350e2e1c58f24a38f0f248e351d3844604ac19c46978e9a474a34ac6970c161a528fbc64309121a328fac58910a947ce7ea8626a3e3047c08251ef9f02144a8f6c72523d7420438451e98b6e1c241ee84f109c937d60b98df4a10719642c485cb2105479e44387fd0ce5479625284e4a3c7173c38451e18e9a1cda8d4c637065a06f48d451df8b8e19547d551dd9f32476e301834489631f2c3f8886705b612c438651d98e16475e3f8885aa3ab0a5412a503f865a40fa1a7c2c1069d3eae3188faa9e830f247a051d38cc63f1a8e8c7070981473e8908f98a39b0cb4157886510e21c2a8e5d09f07a60ed427251c9a05e20a28e3c59d088a4716401883ea38708740f051c1882a0f6a8dfc6570706451a8dec139221946ee81883a4a3730ae436251b7836616ba8dac295074946ce1148344a327195c37385cf23263e628cac28f232946668cc8894a363075c3258264a35f06cc33a859f102f205c42c51ada26e224a8d5c5cf2353167c8d2870aa34f173c2ce51a5902e21c28d1d02f22014686065819ea33f3cbc7cc519d857e03dc17d519b8b8e16728ccc7fd0ce9465e36a835f0e4d46560d98264a0cf0efc83350d78c96435a8c9cf9d0ce5439629590e4a323464428f852b13a146464e4852513ad039607380e50d89463e3348284a2b7048c8ad518d8c16186422b445d88ba184422a518b8b6a079a8c4c02301661d928c3c6130c4a11628c2c41b0bde16bc2f8863f0bdd1ed637085ae8f371ed43cd51838cce1d2a3d5c7730f560a6a89cd1390f4145fe8bf8d48a3030664725517f831a36e28bec12d033d45ee305861908b145e62f5819ea2ef1944877517580d2067a8b9c5c7168145c624c916f8fca0e9a8b6c06b00c6126a7d0c62d1f4145ae1fd8774a2d318b436a83650e4d459e37e866903f217028b2c7fd0fd5458e308862504c91aee32783238dbe1cf218dc3230d760c6a87fc22321fd44e63ce81e6817702ec89c516181d21b128afc1af03b91e4e2d385f28f0b0134025804f037e1e7c3c9878522bb) (ReplayFast.packedGroup 6 0xe3c79252ff894604e4291842325fe3cca21dc43b0ced4ea63da93a90b554ebe85e90d721e20ee49d453ad890a0f5a9d5d0bd21ae4ea620a83d2803b00740a653a7a13615e468f50e78dc2439a9d2c3c9271d4e8e9c78675096e216c3f88710a7431ba49cfd167175107d60fa938aa73712ec2244f638c863d8a1c5c38b0ea21d4c9cd8b75273b051c883539b87161d4c3a89394a7330e84716539796ea4e562a78b20a727122482e53918a4647227e2c5c50bba3f129c5c6fb20654296062809c9f8b1c2c3748ba89d8318f44074df5839a09aa1c5c38b271536d60aa82eb04c535166a2818d1b6936c66a0818d1b610ede1db84369b5f3b2425c84bf1d81362e1d08df49b13351c0c68db69a7f05e40be8d2a9a5334a469f4d699b1212dc6c54d3f9b5e063469f4d2982f205f46944d1f813605aa676cd69031a347a673cce7031a33b21b5c36b2149360632c8fc4975736047444ba18a32146c361862506a12e5e5d58b970b922e825d2c5cf1749472636b83c9239239f62518e7ca3572dbc2a78b1a9d6318ac8d54e7d8846144a73cce7f1cfa12e46bf4e299d6239e41d08e28a71f18ac2e7938d234d4dfe291937ea71b205c33a538ba6f21d528e4d1c90b414e261db8626a70f1864229537f8dae18ac2e784a30792108c9bf859ca70b1db443c538396c6148c56653818a9e284a9bfd1c90a254df66f785111cfd4dee25b8e7ca6f30dcc9a3537782d6031482e53759aa238dc0ba8dcea6e707440104d81897236029a3c38925754cee99d934707a54dc61db83d280a301443e1847ea6df2b6c1968a02a6db28a41968b72a6d71bac27a870ca6d317140d985aaa6cf193c39e5365825203ea9b1c5cf26a94d8602183e900414d7e25086eb09ea1c349abd35710dd4d762e38ba8a6b7048c082518f83f2463a9acc22105554d5e64b8c930ef54d562e58b94a6a719a40fa81b123861702764cec91b1a12ec76153518946144a9a7c0cd05554d365b98b1f0a8e2d329a5c37324194d261428fd1051947fe1e991ff0be216a29a3d33b00d610540ec85aaa68b18c412b534388ba11640188fac801b1104006438b8cd60e2a9a0c7170946219299fd1d70e114cf605f82aaa1071b34841533b8b5e47fc0ec53399f56213442b51a38b9e1b2c315919924120a3c44a91a304c94cde1119335881e17ca999c6450d25428e32293210466428a998c2b9039a3fca997c12102094cb60fc86fd22ce0c742e283270e154cae33282a10c8a1a3c13293298b8a06cc9924ff3847207cc0d84f6da2ce3ca42078ff31eda1472993d04b10fe126479786d10c6642341a486a30c063e62992c6330da2167a991c6e70d921f9c3f287691e5e44c43935321a636482c28c851b095a4c7e21a8020a63b07dc0d8531b895610cc28b5319885e026c328845aa62f07340d85315874e4c4e27881930af94c4615d907aa0cf122404d918708ba419c4184f5989163d62987d1990dce0e74986c5cf235b46b490451998cae18ac90485cf23314c2e1ab81bd23664c26926903ea60f0d5c31593070ede46ca983c1bd045247527f0c66922ce07e42e28fe0a3fb21fc30191fca60b08c43228626a53b3ca494e9166a607129485051438ca247ec8a1826890a71cec3088852a3b3476433a5121a242482297ec7bf1115424e8498f98a027123c80951b3855e0d748d9423f8e4208fa042c62101090036059800c811f07f4047407d824e01f28d4c6d9235109060218240846f0dd411b50ad8da642b235dc3590d75461611191848d3f17fc34f52a58c824bf2805c03f20154a1e0899286a1e3163c878526983fa49a28c5c203231541f6374907c835316340d447798b1a1de22c5c4130a110ece2c583b290ab197442a520f8c92483a12ec0c504b94a3e10e92a486470de41915273823a4a3a3c9c21d0f25480620a9200a40b15d4902511f83fa447a8d3c62b234d480e3069272a3eb19748fa514f814e453a88ec219223910262049202a603104c91c51838dea460a85ec6e121794b5e20583ba9ef710247bd4f71805e3dc2042c0eb010a053215fc2bf25ad0b1e7d682c7027e0d4297fc7df1056144a81fc6cf207d11368bb844d04cd3fb604d858f085e218c22d8627028205141e78feca1eb0a8487a52fd86f61d3439d52fb86f61cea8fec499068908de37081d7106247f411b823300420afc07b82fea5f30dec90652f7a53616fa8a2c5f50bfa451297ac41b0a153ff610f8ffc84bb086412e82aaa5e708640ec52f188321a24977c2210be54bb620180b90ec94bae20b8508a5d3193439e52a5882a4a92973c06b00ca097488e801701394b9601b810f0ee94b8e0ec90dd03b54b8603580650cca0aaa13fc23d04fe419296fc04103ee008296ec0c1203d4b6e32286909813088460452d9810a020c31352d7857a008296ac01f03b54b4e31c84230a4e1112805c11f201542ae39090aaa5a30d94196904b210241f27b4d07b1ed24b3e0a1813f1f4d42b629790aca59b108422252cb9f3e19da964c5930b221afc35b84e5258f102c1f6428b85162bb42a78b2a851715542a58afa85070a2c30d828289ab061426a52c58b12195442652c39e522e9a960cf2915194afe5ce920d8c8e48326b1cd591ac6348a22ac45508b2192490152bda05e168295dc2c120e5466e315919aa57302f480f50838de2))) (q (q (ReplayFast.packedGroup 6 0xf444e984a30a460fac39887331b0a163c6ba935f138e1bfc6f886e913be3ca40fc83e926760b0c27083209be34d5c3854d85992e19b44ed8ce907923b0c6c28f0887a30a544c98357055e0cb464b828f0d9a0f440d982d90f8e1f4424c88790e221c2c27a887b138e37be09980e087a319b43aa829513620f444ed86470dba16ac2d7841526360f4a6bac993055e22b44589251224a49f47b9806d033635d40d981d905b2005c3e387d1013a126443c81630e1604cc43d4d758b5616bc6ba90788c2f4ec4336875508aa06dc1bd92f91ad2185c6e08a031b8728ec9bf8a129b830cb41ab8eb71dea36166b885e88c2f4ec433687550c9e0a3c1bd823104d2025c049845525f2099418081b30e7a1acc6b481b71b0a028c30b82869b0b1b349c1862b0b3e21043e88d851b7b0d5c81f4d859406148c5144455a76219b43aa8d0b08a935fe1eb845c90db07e418e4455a76206dc43693cd0cda1d541bc84549aeb4a6c7944d059cfe3b349ac85eb1b7a30242d38d049ad704cc28d4d118dfa07e4190445585721b7c9068d1105f206cc6b4873d0c524834366845506b208a49ec8255159a1efc430867908ea2c3a688d20d0dbe19b419383351ad235c42f48d111dea0d641f54d118cda17a422a83591d1a0aac06680c51dda34442208acd1ad62b4a6b8d167266e3ca26b5d1df23ae41f26b4c5c522ce4d8a436d3b10cda1d544368d0b8c9a0c8a674c3bf13b610248d38f29205e277c43b907c992f17142e58c93a2ce277a43dc6a30dd20d1c1a589df06fe08948c7486d852a4ec49e6866d0eaa0de41f547998d9a3b0c38884bb1b191e4e3da82fd0bb30efc07784c688ab4ba41f5d20d1362276c1e8d37f13790b7e375886c836f4ec433687550d9a0e2c46788cb119a234488089a5052a4f441aa87310e664f544fa832d27ae2a2c16f83eb036e39fc2f58ce907a21e4c6b58ecc87a319b446688d1134a0a5473f85eb19d20f4464b8c930c6216ac72a85c51812088443d89f326b23ca404c824b08aa298c20f8659267106de3369251224a3f3c93e8f731b0a0ce407980f1033604840978e231b8a3aa427a84f9097603fc74e87991a161ddc2ec81b71d5a169c7294d0b816e02bc75284511a0d0fae52983eb1cfe36f410c825d25e60aac685801f00ca03341e98d059d8a10fc76143eb91a249448928fcf24fa3dcc6c28339024204bc75484f5097629c474e86ff2536427c27542dfa7620e2c3669101134a4f544fa93d106aa0cb49eb8a8b0cda1d543998731052a23444668d6905be0fac2f58d05043209749798f590556005c00d8459033a03ec217814d02c5341636689a527ae2a2c3188d0499d316bc2d4825d181211721f5c6cd134a27d41aa93d7151618c433683eb1a0a33a43c98e811ad7172c8b38a8c99d3117473d857326f50fae0ac91f926fa29ea16fc66d22024ec41c589a5052a4f449ea89f5065a1b341aa93d7151635a43aa87330e6218c44689251224a3f3c93e8f730672066c090812f19d202240b18d0503b2007c00b801b029a4c0c16f8a7107d612e475084d31b85341636685ab0b8a4f7442d87cb0fe21c4438584b90d460b6a674cd6b1a0a12e46744d6b82b235fc25c8d751ad605b46b84d7f9b8638840b68df09ad30e2c9d887550e661cc4529852314f637046bf85eb1b7a084410c81d90556007c00d82c300ca47fc07d83d30dfa3ca46b484e3064136f62d585af04424a6c7948f3a9aff35fc0ae81571efa38646f7816d1b7935fe6bf8e79097e39ec98d93c09b83294c92891251f9e49f419c819b024204bc9ef81d9003e005c1e9809d27c2110c70f81791b814f8668084b71a094f7e2d585af20f24a6c2d892c0a7bb19d432c8a62a7b7019c2f953599a1639fc76680c526b14f66318859f10821f143df885b04aa180c33a53d5a76219b43aa837927a34ec41c59101134a19b43aa86cd27aa27d4196836327a24f5e31881bd0b9e3ac42cf86a320754f569d8838b0cda1d5436f92e914a64834545937f14c544069d8866d0eaa0dec88042df8d9a10bc9818a7109421bac27a870d10ee21c43fe88110f92131416f83bf0366114c2d78a6308e22a2c32c93cf8c56173c33953a388ea19ca880d3b10cda1d54327838b220229ec906873d15161acc531937f2142294a9bfc6590b9e18ac1e48475234e205e40b8672a2030e2c9d893cf13ea0cb433687552746193c36692f9151618ac2e7937f14a6026c9ea8a630cb24e3c33a83bf10b6116c3e2910127114dfe31584a30d9a108c1e4937f234e04cc41f880310261124263808901de05a29d1c6cd0a4648345298a8b0c56173c531865927464f5614793d384623efa8ddc38106b246ec8d953d1a41a2a2a9e7d3b1279b19b41bb8754a66b193c97c873d0d5a170499a85c2a7971bc443351fb8136347c8fd53c98b121ba49a05317857a4c5a9e3c4f509854f1606e80fa89631b3425853c389761c429e0c41307a539f62918e7c9d9309d40d84daf846e4eba68fc375033603e468f4d699b5e35a476453bf884e144a8fdc6510c3645ec8fd926503a63d6298bc233262d4e26308862504d5113611893890ca208c42c790bd03ae11329c4c58f0c9642f49c493aaa77b45340b353bb852a0ea29dcc08501d6189c11e814ca76f00bc0158262a76b46948d353b3829a03740b553b18cd6) (ReplayFast.packedGroup 6 0x40fa746c63d06ae1b340de83c9207e20f42d04d6986ae1b34327837b25f22e641e4863504622114132859d036621043e8903e87a74ec456e8755071606dc116834108aa0d5c157832d0e321b341e989e5045218f42598b9f164210846b485dd1f8a2ea443b8e6d8b1237b632e880e9ad34e848b38ba90b121ffe32e84b10c1112d67b9905c896735a43ff8b7487a74ec456e8755130225f41c581b7045a0d0422a8357055e0cb414787190d9a191433282311c2e2e7c2c78e2116ea1c7c9828b210866370c2e285dd0bca3f145d483d310ee21c42c486e910921f2443291f5207e0b6c25a84b3169e06cc6f68ee09c434ec43aa838b036e08b4157832d0d9a38842ee8fc517521e644384e2189464ec43aa86650c8a0e2c0db822d06ae0abc19687190d9a4e848b392db175215cc24785890f321aac43887d107a240fc5a781b30dfe472c2d64e1784620d5c19686cd079218d46748d690b3a2dd4420902f0fa221dc81f83d103662d3c1328ded84ce05640704dc38c8a4b6c247932107a6073c2d64dc1a25e0f421a0c38b276206dc11686cd05720d0438d87530dbe0ddc1bc8ad913c2483439e83590c7a2e6430683c90cf2148c5b788450b3a40bc43b82df16921bfc6ddc4a50d8921162e285c922ce2e8a33ccb991dc24a6c8e08f291dea17245d14341851e0e2c9d881b7045a1c64366897d13021d5456e8679192e2794114863d06822dd43ff8b9f164210846c285c50bba2ea42c486e90cba213c422887123ea16dc3848b4f07ba13c437f91e49b0b1b8431f85ab03a24c823ffc6cd079233a42ce8837205e126443b82df169e0384099838106910d069d8828f0eaa325c4f2863d071606dc11682290cf21c643668523084635a45cf86e10ffe17142ee8ba90b121ba497f83970e1621c44129341068239f23ffc63f0cca459c34885a9175211c41df8589088a2c843ff8d758cba21326b4c5230d9a0f24674859d106e341641184991ead33a62e285c9273d325e4c0897d05721b343228375266208c4298826904ca2e7c04481b3079218d42d0883f10061fac408d32116e91fae291910a8cf326044be82b9051e1b341aa8359073a279432282310a6209a41328b9f012e06cc0e983c90c6a1684817887707a241f45a78ba922ce3ca47b0819b066e03e408085010261177e43b834905be04cc0708b4e8a630dd437090bd21ae075c873906f24fa105413180971ee511565228753148108b65498753151d06de22a81b7276208b42ef866d0eaa19343f58531065a0abc1ab88110dba325c1c083a50cf21f9c2fe9236992f171464b85ab0c6206cc3e7481186ae0abc19691bb1ad21b344ed862b137a196433a938f10b61f2c3f893c305b514c633687550fd614c44c98359045220443fe8fab0cb2284a417c2c5004120463ee887705be28749818fdb14510b7e36682de8fd719b4366837b25f208c46b4883103661fac19682af06ae20446e047eb9476284c315859f0cb24e323e7c22906ae0954823903e8c2f4cfc7d545df845a11540db93b10c2e177a33cc3a50fd61f9c3fe87d923b619d230bc32d0cda1d5430b882f0f9e33a433c86170f9e20bc1ab832d0cda1b346c286dd237622c44568d051f9e35d26c2c82f065a46ec6c24ce98e66191c6e0482f86ae0abc19687cf102321ec3f4838107491f3e19691bb192d19e68dd89b08c2f0d5c157832d0cda0dec97c8d691b82185c43d8acd10b618bc33a8659161d177e1168455036e4ec438c866d0eaa177c4c98359045219e45098a030c5e14c432c937f08424ce433a8a3b0b12216436e8a3f0f723ca412a929b236d19e6501862f0a621ccc3238a3b274a0f241f5865510821f1451f87bf10b6459c12b86792382110477045df94064be46e1458da2ce2daa298c5c50b96459c51f43d18d9a4daa116d3b10cda1d541e8864d08720a6414b8295051e11540db86cd1cf6264c64b832d06ae08b436e920d0a62177c43888110f92163481f89d303664c0c2d789c7077e128486c45df915622bc36687110e1613e427d86e90eca21ac4ef879d22ce07e42ef81e91cda33f419c91d302b2048470b8ded02da36ea2c6c357104a1f647ab45318b2e0d5c157832d052a325c21c82970e321b342ad87cf13a614c4981882f138e1e9425086eb0e1621c43e48865207e16340e0487b8d9a38823e7c357055e0cb414a8c97051e1b343e787110e1612e416d87c7093204e443d47cf86ae0abc14788710fb21e644ef87cf231e0894288834a8f9f0dfc8de47998d9a4f22116c357055e0cb464b866d0eaa19344ed8ce9137a185c6e0822d13a610bc22d815923f108b664b82af13b6185c32c862b0b0e22ac45787190d9a128c213879905b61f343e387cf205e203c4118813234e08ac116851309860f1c1e1813b09f621ca3cccce913b6325c45588af0cda03bc07980f11d1a21dc83e87991ae2277a746c62b0b0e1c64817880f234e08ac11683c71d030f0c43946178d9a185c16d84b9097e4ed438846178d9a185a73dc64d06f64be404d8fbf04c61894119845b274e49fc0ee4e798cb24e8a729c2db0e2212ec9664e218f961fc470fc2db09721c426f8c6a30dd20d1c51f837f231d185e3e687d1205e21e48d384b70e210fae1e491a687a30a541478455036e4ec433687550e361b3430b89931362325c19682af06ae)) (q (ReplayFast.packedGroup 6 0x220243dd0990ed621ea6b7c1f7264135a633590c099fb051c070447d88fa02bc33b8601088d2e860a38ba099d30e5c1d18e3c992f1bd47dd47f3804a00a426347b190161fcc1e542b783ca1ec415b49818b961ba4385497182e60ea243dc367236906de0b983a680034ec400081b70ea62ec21c5c6590ce908b62c493ca836f0e2c9d88001152221ec5d681b717622604116838113c608a43188a4306ae19348d993070fba2e743de87fd0dba09540d985ab0b8a25c433a422da2461934907809b06f608c45ce8b1f04d618ac1168659235d260614782951cf6278a43dd3b100022eb40db8d0b176106de1c593b100022a440db81b514860d5c1578adb0c5e448c43d8981173a4be44f18b1f0452196423a867710b21f645d5c38106892606116834112e3196458f487b87164ec40008a9106ae0abc317828f052a278c32792f906f608c41328b9d03660f242d0883710821f1424c87d110b60b641cb822d068a2c7c30193a28ecf126487646a58f521d9a33cc2c31fe512d61c081391cfa20b48864455847a08e4010445188ea4b321a0c6d70c5e4e3444141b7836e0e2c9d88001152206d436f8379257e0ddc4f1838106b21b5c56d82b9045a220c9ec884103661db491a82f8845b17142e39167174d06de14a8001276206d41bb89e2836b4ec43aa400186820004326875307164ec40db822d0646115419681b508a21a9432683230ea6483c73d809b04620dec8a185e9053a07cc334933488a30d5c196864d096a459c907809b04620dec5d18b9904d641f40d988710f9240fa0dac357055e0cb432683230ea625ac4b786cd051e39ec4f08293052212d42e28381261646cc33c8b990fb61b743e587f110f640fc16d870b0e2206cc0da824f01e61ba427c85af17461d9422881f90f3a079c67e46798d9a0d5c19691b30fb612643f887e5262a1c4225ac9e107020d5c98591b317321f6c36e87cb1d5216aa000d3b1071606dc116800108aa25c419687550cca19e41a08489130212d4321869112da0df47458e7724a2449494682231ee604bc5d54971a76206dc000845506821d541c5822d0912190c332828f0d221b344b689e507020cb498591b3173e1f6c3f88fc492db026c84d918708ba099c2169152902303bc26145df8732388a000d3b1071606dc1168381276200041c581b7045a1d544b882a113ca08a433c834109121b344088b9f19d221142ef896d16e920469d8875512e21a1c1a08643130225f437085ab03a24e544084971a7621d5433286790682190c244838b036e08b43df869113ca1714114838112e22dd421793030bbe114c5a78b2110923d4c8fa8f29175125c69d88001071606dc11683410eaa12243df89e50452190c33286910b8a19e4366896d108a2e7c2ee8ba90dd204e436683490fb612643f887e50e124c4c1d4496d8fba3cca422c637205e1ef46b48257077e16ee044845c800319e41a093b10eaa0e2c0db822d12da27942448643051e199434885c5000210bc9818453169e2c847a982df1e5221dc5d4884923e900061c08b750452000409c84a306921f7c41588450a2500065ba84a3091204e43668643051e199434885c505220a4c11482cb12f625fc21c871906921f743ed902f0f7a21243f882df12e2325c6b48b9f0bba3f145d483310b121ba4384886709f20acc3b287730ee21e743cf877f03ca070c2dc85bb0bea197412c8001011935a631b859c992f1b341df84b7097e1174388815902c2057c1d18d6e92e31f6c3f882b90b8a190c4c0897d0d9a25c45cf86e11f8a0c9c17c919d03a2169c7d6845292e31f6c3f887dd205e0ae436686370b3a167c1df84b70366114c3888ff31f5a0c9c07b82f692db0a3c24487be908b109c59047bf86ea026c8c38fbe8cf30d049d8875509120e2c0db822d06aa0d644f2809b230e0a847df44b5854212d2259c38123650f4e8e287ea86830e2c9d881b7045a0d041e98753096611541968357055e2b6436687bf06f64be45cc83c90c6a211433c859d108240bc3e888771c3d1efe19686a5a3762782259c75306ee27841ac822905722b641bb89e10c7a25b44b886cd06f248345cc83c9108a19e42ce852310822dbc3df825503663fcc99043d3a7620e2c0db822d07a6115419683410eaa12d415084b2896b46ec4f244b3a76212cc5ba871f071606dc116834107a611543aa832d0cca0d5c56e898112fa1b3432282311c2e2c845cf858f260a10cc6e185c50bba1a947e28ba906fe21dc374865d050a21240f185b889674ec41c581b7045a0f4c22a832d06ae2b743aa898112fa148c25982a105460a941be8eb724a2210c25a44b3a7622b74291838b036e08b41e9845506820d5c3aa8e8b06fa19147108e17173d0f4e9d88add071606dc11683d313ca0d64114863d27620e2c0db822d09662e7c3aa898112fa1c643ff8b751b0a2c842e285dd08422ea42c4865d101e0e042ef47ff87024bfa2efc7dd0bbd1a961d293851f890f4e9d88add0eaa0a8464b434187164ec40db822d068211541e9875315b20d5c157832d051e1b346b489e1045218f47468b990dba191c58d84210d4a17141c091b30fba1f6c40087cb0fe221ec81f82db0e22093c9cd46a586ae0abc19687190d9a459c7508ba30d421a943ff4ea9836640fa750c357055e1c648b385ab174606cc2c486e92196) (ReplayFast.packedGroup 6 0x230c52990dd14c618ec29792cc8f2721cc3918cf5273a294c1be852f0f2533d636988731182221438f8761119a2344529852f19ea29c4252888f2642187415e87930dfe3fcc17986c48f271e4c7754cf58fe21f8c27a82df268242b23c9ca5314c6118c2348ee51aa24a6c05d8ee1087e343a3b0c14721511a9688086650b761d4400086d30c8a40e411882a119ea415434886a50b8a1d8429786390e4a221c442902f0f961fc444182df1d023a843c9832d0e161a8c16c81b304ca099c1b8815901c229c2750c23120aa1c7c1ba844d1e562a2a740c35506ca3cac13291d70f2533d698d867b09121a1434584710ea21b4c7668761119a2344531852f0c7210846e187251516221c1e48801088925b63f883d09187269445688b122863caa460d0991e6e26c2439c35506ce269445691b68f2727d445f88c31d411d8652988ed11e23a8233ec381107116ee88087510f2619f4244800119ea1b4c2dd8a290d4a274c84c887f093212ca352c6650c860a844b686908b7719f488087510f2624ec49b8b730c8612240008cf506b61b4c4398887110a21fc3de87e30fe2126433282b91182274c114863b1e8e1a941c08349068a04dc09a86a90d460acc68a8709064e0cc419784f91d022d8c37085bb0ec13a0681788450b3a0a4c7404f478cca171499f8b630dc23d1a352c4891182274c31d82290da60d6c439866510fe126444287f1110e1ef4817893b126e190c389838108de0d241a28137026a1a8c1598d15065e42745b186e11e8e17742e28b6b23b6212432e880f0b72109435281e4a13b4cfc802c709096e1672460c2a10f7d21ce49c893d2132412c4e9823716c51e4e00090cb19e916ee3c981b30b4e16ec12c44a9820612a407647618c863d1c2d5917b036642720dcc1b907860f1c149833110e519f60008cf506b644043a886d3251a1ca4443888510fe222c81788010f9612643b690f716e62aec31c876126da28a481f867d26a2230425989d2918328a40d9893b126e090c11882a104ce02241578381068a23041d383a5045611240cb8205078a40128dac883079247423b0c00122021d4487b8abb0c7224ec49b8b730da633d41ad928d0e52221c8178665236a274c15c867d26a22d8c3708229059618e4369835b0e5221fc24c88850fe21f8c44387bd10020e0441c8345026e04d435486a305664d642e2870b0e120c9c198832f09f21e4c0d9825504b202c43b8878f0ec203d41e084c6a6b308a431c835b1e8e16a423883bf259a476a9a8c883267f17142e4858c8cfb19f431f916716c641c45b551b58c8a0dd411882a1236246d413250f780021b4c67a835b22021d449469078a1cf17748b34f478c7e1a443dacf470b5517662e48ad283af075c3da85d921cd1c063f186d30e26161c44183c910ce1c042604d1591161db444287f1074a4afc3854cf5a2021d4467a8d1514f624e449e8643091219949a3823b0712441c0ac813f0286116487b93489a2b34548808751234d345667a80010a4a440432184890da644143948d15220d4ce619689e2a20b0d549a34d1590fe208c44287e30946149436981330a26107c22c845302a20efc2be84f1098133d6880875100024a3499f8cf514a62aec8838a0306ca1b4c394887f104604cc9a84cf5a67e00048808751251a1b4c31c872511161db499c8a7b14520d9488382c11a2a0dfc88289d326da19949a3823b02b2054c67a817f0759398e0908fcc99eb0dfc147839b050a33d4108824f1c2534569b683a5051e4d5c4e98665268e08ec1c49107050a05641088d15049e398a9abc371268d4cfe8808751267e4cec52953519dda2a929a0c5c521b94cfe8808751267229ec99dc36d268d4ce600091010ea24a348d386d3266f18e4392887f10463ab473e5335a1ae1a1c29850dd877e0f24545863f21b94c5655d92ff8a9e2a9295fc5c5051e1a42946c52f0a4a2aea93fc459275a116a91ac1f916d523063038423068a0abc51448bd86ea41ba23ec2bf0d8908b63698713094208b2237c6050d4e0d12194c329052a46cc6c08a1286530ca415782b31426108423e4329868a180c303822b08fa11bc1948025004e0b72237c6070c0600ec01a891b08ea11ba23ec8bd1182284c23a8d81053248d223ccff30366074487489da86534a341d283a90cee11f4194832b08f249fa946c297053248d423c867111064014195927f8eea1d943c0875f01160f042245005874e0b640ca9004a46b111491a8446a4fb0d6c79d523788e215f291ac3c10116483e3af877ca3ff06cc1478266a3b73c2457d51d783ae2a2a754c4051d51474e2ef8e7e8797166c1e551cb8a4a4d42754c0b31d5202328e2c2bb20ed46f6359851ca3770f2496651b791623caa8dac1b321d22d8a8d7d0e91475469e2a78a62a2870dc41b68992a217044c26148118afa05942788810a203000439181b4a1db108440750d9a2a203d2865c35b0da6149483cd0790e511f563ea8332a0f33c2443f50118b8a459a784c49910460d6c7844fc58082010c2e14fbb8c4a099a7abc7271a0a21fa0dbc1b722193cee393887f0932208c784c5251ead3bd619683d09ddb128c9df4ecd86e22e82761c14726213ab609991068bbf177c74b4ea9a02211fa750c3711e553a2e0d583209cf719542e586e90b71388681783ea9c3f0db47954e17871a)))) (q (q (q (ReplayFast.packedGroup 6 0x43da0dbc3830dce1c540db51438fb6450a34fc69f0d56219c7f39143912647720dbc32d055e0d5c0db84b10d3f181434f41b786ae0cb41c187db0fd206da88cc6e72203195c84950f7a76243be87790f38ab2154457750ef96b2153c58250dd86b60d5c51850ad8a9a2822851cd5302fa38e27e1c6651f85427625d8d96a0ff18ec1b39092a0e7199498250698d6613ba7b7c4e909ce129c1f64f539c9a3b3c1d18eae9e8f16242138d749e57061c6a94f2786b63bd61ac89d69dcb21c41e84ea189ea3bca740c75d21f139b63268fd89c7b121c1eb4e038e6a1ab47e54df19aa606346e84ded865a128437583d110e21f6438c8357055e0e0423788649b5f299477a89ee924324844df8daf165912b61ba82c6895710bc3f68fd508ab12ac25684550c4d370e02f80310056016493d91189b0b1fc43f186cd09861c3419880f49a2b17245c14cf58d9a46d483e496da1321c9431c89a8906335546e981751c790b1e15093d2846b0dd415d82351ed220c40e682c691a310441ed48c38e4a429c31c8abc9183208c1ef42b7949629f446083c9056d230654190a714f922c61c0930a90ab193442a4873a29a0a0a1a1c32d0685218e118883090bf4bd420d93da90ab0dcc39e86b5071a41ca40cc2b901f20cdc17d46678cce16fa3ffc6eb225e0b7a3c9c64f216243ba33ec1b301de0bfa30bc41307b516ee32a85cb0dd2185a226c22906b21ffa0d3c52909ee1b341f585cf034e40bc35088770e110f7e09c8e7c879f00c401785ae86870d8c9eb422da6e64ea20d3c6cd07923fac1f540d7a4a241fa000c0010da644043a885bb01ae08b42448643085e11640449303169a114c04d89e306ce18ec84c88870f7a212433281a715222c7c7a982292586095c95f91f4845b035c2dd91010ea2000456d83cf15221b4c31c852f0e4a21fc24c88870e2608b44f18229068603847b68b1f174e10847364343826619f2116c7130c721b4c2978725110e21fc24c8665110a25d44bc8645163e108422680e110c62d34219929d174e3c9c2c483df0cba08b47018343101d1136118897512f204cc0a081451f4e3dbc1c08433221a482c9988a42879f4e742dd40d78b7644043a8800101ae113426a84890c8610bc22c8453208a4c0c1ad871f0da6025433283cf110a21fc3f884990f261fb47ea86c30d7212ac2568f630472008401f8041125a0c8419383d08f270d6c099814107021c7c41c8349116208947d38f62879f199438f9099209622c44ed858f079e3d8c11c920b004212b43f644d5891242da23cc4a1278d113600080d706b616ec88087510da61e4c070844d1182221443f8819093211e45568aa5094213d43758f6d15a6230c1ef84d488f3000436991010ea2035c1ad844d118221fc24c88850fe21f8c44388550f26035c1c080010c7214bc8178331065a16ec07080d706b644043a886d30e2611bc7b68873094213d437582df0fe646d485684c310be17141df83c105660ad407a878d0a364c6c28c8611086a1acc25685a908f2256409b875e90e7271c5768b43045210846f6444d90aa440433285bb0ea240e411882a120aa11349b783752145113600091010ea2035c1ad885510e6221c400902f0f26113245ec1cf1fe511362dd871f1faa44043329305083e0cb40708751089a284c2aa8a1c889b00042979101054208c432286650b761c7c3a88375089a41a45878555167921562dd879301c2000406b835b22021d44369871310aa230444388850fe20f444e38aad15da08a431d84211eda39b45a14855a20219942dd879301c23f5400080d706b61c7c3a8903904620a849829055086622f479b874120962ab455285f7159a0f446e188770b8a1774424885515a522f62dd871f0f263f548808665260a10cc11882a120aa40e4070875100021b4c44287f107a23db45a186e920fa1c2c59e85c51b8521ce1938f3720964dbc56682b911791e4e00080d706b616ec88087510da604cc0a081450f2621cc4608887110a21fc81787e30fe2126446188d1086625b2468c00122021d442dd80d70a5e0cb4369888f11a2128416f91b50b8a0e0488085bb0ea2000441c88ad1162264c6c289da90e70cb4332835b0e3e1b4c81c8231054241547d39305086600844398729110e07cc99882c3205e06c49b781b3039e18e48d74793828a0504099835b0da61e4c460888710fe40bc24c88c3263625b61c084798c720d6c3698839221a0d1c45688b113260ab423c802091a319f44e348c38cfa26c23c9c665028a0504099835b0e3e1b4c322903904620a8482a8fa7260a10cc90588730e5221fc24c879306fe44340f993311be20a1c82d8d148f2708c48799349229a1e4a439c23106b614bc1c081f326620b0c0d88a0303664c248864149a69207cc0a447938356099a352c4890b7b190c262c42f08b10ade44287e30981035e2dd91010ea2000436986650d4a1e4c2448643085e4c0c22980d7034e26944fa8a7121320cb44b68884834f1c7c0a3823b23e5035e1df86d305961d844618a712132128427a86eb110e22147a98a6310921f8c3f884c507a20cbc960822d0cba0f7c2de80d7034e0ada3c9c00122021d442dd86a510e61b4c39188c1110e20043c984710af21a142488cf5273a23344688a5313ea0df4990852f065a4e4c00d8eb7024e03ea67ac2cb0ec2) (ReplayFast.packedGroup 6 0x26fc54289d912962b144a38a330e3208a431e832d055e3a345be86471fe21d6c33290e7170a162437484b10fb60d2c0998455083e182432e8b0487830ebc0eb83c11351230e7f188388783230c9d883c11666155c5c743c1a7620ebc1b68cd9118626fc366894512da221c442887f205e3cbc24c83c10dce3ed483c855723e62cb459743c18fc64ec41d7836d19b20b2c1aa89bf0d9a2a141e089d8928b26fc29791db15890f064a48ac5128a2cd411490af068a04d425084f50dd604dc15983c11b09230e1d781d7118626a69ce837c91871bfc0eb84a527620ebc38f89bf0d9a0db415c90f10a2e187421984350d8a0bcc4818133028233644618ff30a5e3a844d4490381c2075a461c9bf0d9a33647f988c315fe21fc4ec8f2f12053fce5c7855916052bfe66c86cd213221fc7978aff12071b9c7cc865f1202240c7f9802095ff3fcc57f4f418ab22a62750d0990a5e21fc5258499215d381e31e86aa99b30e041c28a8495ff252c4a3802087831e3426083c10ebd08b61e7822c909f18f453e8f4113dd11be3ec846f109d2abe277840d07750ebe1d78ba103ad1e660a38351089b189428e43af8f32266c1d78aaf0dce1cfc906867d14fa1b7c4f791a90b8a17242264799955e1cfc1d781b70f320d6457f4799955e06dc1d7873f0f322bfe66c898c8f332abc1c18229075e1e6431e86ab036e282455783af0e7e33624ebc02f005a0bfa355c65f0842451a1d7caaf1c0e0ebc36689bf14962a0c2978fd310fe3cbc4cd86e7070a48243558afe93ab140c7508a648d5714bc7e98887205e18f47db8a7f22ce439c2e286aa875f2abc70381d7137e1b341c181b7075e43cc3738e0721d226a44eb89d50c724402879c73f0eae1b9c36685031d4247ca874c6e70e3e129437f8aff0cae0a548cc907f21e643c45184aff970e41fc32f8afe875f2abc70383830dce26fc36683af1352275c31c90930cbe26da1d7caaf1c0e1b344df86e707061cfc3ab90e90c7a0ebc2818ef309ea2ccc8eb8fb7110e2cbc8178b2da2ce439c2e2888316590ebe36689bf0dce0e0c39f875721d218f40db81d70e3e132c25286ff145a43cc1e48ee3253647041ed83d91dce3be403283f30822104c00c83af0076175c2e4809d1dde3bcc1f28d1309f61fdc8c450f396f641fc32f8afc945b43c48738a311f6e28b2874cac320fe197c54c50798aae2a9a557caaf27622a144ec907919b228ca83cc9bf158a3a349068b7ca07f12648d94f97864e0f2436687c50fc643a444181b30e0e0bdc07784c8955f2abc9d8838115092d562818ea116692abe5578e0716aa14bc7cb838f0eae3bda7cbcedd27621d5a5aad3b1171d2abe4df93b115890dbe1b7934683af43cc0eb8b5506e62abc9d88b590a46075c3669337171d1f4633087d099b31b7c33ec67d0e712d569a381d6955f26fc557854f153111368b38a7e83af1134539855103ad1aae4418a7c889b075c0db8cd90d560de42264aefa41222341f546ab83ae11342a886aa8fa3177497b85a88d5706dc1c18a1f0dbe1aac7aa873716a219043278b550fa22722355c1b70d56287a3ccc9bf036e27ec36f83830f323d5439b8abd0c82193c55f89a90fa30a548cc4799937e06dc4fd86ab8dbe1cfc33ec75b0c821cf2226c1d70d9a1b9c226855107062d5c1ad86392126197c577444d937e154455741d7937e3e5c9d88ac516b22a140eb8379096a28ca0ebc9bf158a075c7aa8b7d0792113439b86df14660cb41ab9078889b3d545be86410c9e2e244ec85cf06b23be48e08ee283af2d640eb8a33089a27641ab875b137e2b14291871b054219943c99163036640fc68287c6889b0abc1ab832d0eb619042518717137e2b143668e8d16fa1b748738b850b121ba43cc86ab10e21f443859369207d075e3ad864116b226fc56286cd0dbe0ae422689d90272128c2918e7d104e1f8c0eb8b7d079218d48e4867d098d11364df844d1589380e3208e02a15b47041ed84110d1941e675c8ee324a20f6a7cbc9bf0d9a40547cb835527622d645429079171d3f0637484b09f2f26fc80a93b1150a1d5c5c7835b1ded3c9e86e89ef06ca2a0a77ec39f073a39347578fe900d203e409683db1d97368c78f84bb1e15381e793913499b342b450f469f8e2a1a7a651c6311f2d1f2615783570e320cb437584f509421b341e888710f92219481f85870b12336465181b316fa2e143ad87310bba16aa6e0c7570a061b3459a8a33150a128427a86eb065a1c641578cd91b8111567ea84550a39377e37e903295c3054c72549bf95c24de44df4ae19bbe2b8487b8ded8aae48726efcae1137e43dc9bc93b11bd92b8668589bfa1ee4ec44df838507022a149ce927a937f4ec487b91d1257e377c36685570dce2854599832d06ca4c8c1d2828f1f8226fc83f865f15c1377e3ab8503166a2e3c51984f5065a0d9477e8ecb1de644940018309069a392c6ef816d1c0d4afe8e890f723b64ec44a589471c3e49ee59a854b16b147469d890f723a2476c6f6521d942a06dc5324ded8d9a2cd45428ded1465474687b91db23a147ce5988b33137e195c83f51db8aae48728ebcb33213226fa8e8d3b10eae43dc2818b35171e2a1427a835b1de60d6c9d886cd06ea276484c822910fe1264784834916b246de09991f8a35f195c3169092a33f467c43f50f7a606)) (q (ReplayFast.packedGroup 6 0x1a4a86ec6430d1a4a2c34950d1843a0bda85dc47108b1423624488110af63a348074a378b96172451b473986f21ce2845d08b08910f3e32383ce8d574edc38f86aa9b3712dc6cd476f8ede0d1283cc061092941c620f87c8a0df184439e506b8a522b7282ac65908ee19ca66cc64520e608c481c82a120aa1a3c3498cd922c5380e3a68e029b0318bc6c0500d8cb211dc9e74ff389ce102c7b744478266111a7f1c54502813f1e81387249f7f0a8496d4f978c821d4c39d4f7186ae0b627aac6450cca485a799c71f0b2219a47b24f218c7243b239cc6df0e713bf636591e29d871fc48a14ec188ee11ec54d4ea188f627da746c6430912106c209938723ed394e118866505420a126f6c665050d370e0d091390385370609985189b5f13dc0a04d8b8a32146c359900c9b0b08c41434d758afe4bac2c04d1585d605aa67ac6750ce64bb43844cd9843a404a408c4890b01111e408816708e2111a5c4c7090ce613c491b4b7b812a10c422c433f8ed212c419f8728845b18fc370822c96ef451484945ff894617fa5aac0ef05ed2a9e2c88aa69667191434749459fc61cb2432c661128917fe29288650bee17fc8cf87249663186414346ab8d563fb2597c6431b852cb69b085c288f31b3423c4aff843e3dca561c58721a2429a55fd1171109111e04484469297252c9044aa7894a43823e8c6410dba1f424a2c63f128929f609987ec94cb08a41b083c11fc60d1252bc719045228c62108ec0918f1b3483848658e2621944338891110a231a3ffc6cd09421ffa517c5910bd2338a516d03720a528ae41e82dc942b0abc11481bd0696493416e49d5870e46ca4dfcf71063526a624c88368e6f1b7c1bc873692db05f46a7494b91221f648d949458bba1a3a255c6650e3e190c255492186c2230c835491f8272149479987df1fce20ac445872d0bf6472a481c61b04d116a631f85a89193191413348c7a2621c92427d31b263e145a417cf2f09324772412c145086a1472402c1f326911f262c48d748d57186c7df44b1904a1da485d91ca883b173c5bb43c186c23e921a4c2af21a2465a15bc3d90839075e1e089fa8283050415b8ecd03ad0ca60a3907a856f0ca43558a65056e2a142a98a56856f1aac3e48a83137e292c19482b7028236bc43b902f09622a041f5834889631aac3e484b115051f264df86ab14960ca415b86cd0a6242046d746aba7620ca428181410d56193c40281b70f922cd2402c2b7146628542a98a088d574ec419482b723b63702258d2a502810d2697c8a7c86531bfc15b832913de0cb44df8a4b03ae12940a086cd276212c42988a8314ae1aac1a4875b15023d549bf8a7c8d570ca40a086cd137e292c9d882b713de0cb4258853106f62a0a298c52f1fa512c654286e7110a21fc3f88f2f0e1617148b38a7f19b23ed2194c1d7094a0adc0a086ff27620ca41aa90dd0c9e12c2194d3b119b24ec437f81d7094a0ca40a0837b0a6116ae161882e8a63075c0a0864f056e12c61a484558eb61cea1a4c64f0e3e08c433282a10f264154132826906920c041e6d14d050d0d26858864f0e3e1b740e786c5058a1152194d3b1079a0d2415b86cd096206dc1578b8f171214bc7e98639110e221443f888b211a40bc40088050ffa1f2c24c876d026a04dc19444b1946228cc517863922310f363ab83490dfe075c25282b702821c7c36686450cca0a84349868f08e217141e6832d036e0abc5c7852f1fa618e4443888510021f2c3f88e5316090f365188a330a5e3f4c31c8887145a40bc4418a2a86930adc4df8ac5036e27ea15bc14106ee05040eb8ec3109e1d5c0a081d70e3e26fc36683490d5616ac28183cd09620adc1e48a8316662e3c1c184f5261e3c1c5c391c10c8a42b479086611a290f361ba82b9275e41bc85e90d70c964eac37083cf0dfa0cd419b83cd0be2004c03682a90a6116ae4278cd903ae1c7c37f84a521e226fc1a486ab0eae240c1e485ab0dfe3bf477f8f0b1d9e4a6c1ed8309082613aa2d5c52f1fe50d260a08375109e1d5c12181d70e3e26fc36685ab0a062d544ea8ef30dce0e0c27a8edd16662a9c48f852f0e5218e49918fb92126221c442887f165e180c32b902f09321bf41a28349166224843548133118d16ae0a08375109e075c38f84a50dfe43c436689bf0282232437f81d7094a1d5c66c8edd12060f24771929b23820f6c20984eb061216aa481cb7d0ab22bf2464c757158a2af45618a4b0dce412c31983832126221c32b902f157e08c4995484f82820ddc42790f8856f26fc35586cd06b614bc53284a109ea0ada463c7f10fc60dfc3668f97110633d41e883a7074a1714597912b1b15213e0a083750c7a1d72355ca4b06b62b0a31ec645071e08c41508ff7229a09a2304c88f0c323f1a2d5cef31df21c1c75c44b194fa0d6c5bd44558c4a10cc21a926500410f06517847514110ebe37b86c4855b1aec3db4141875e0f041bc81d706e64ec41aa8455096218f40a2814119b237b437381d70e3e26fc36684a50dfe182446488c7149627bc52b8fa7065a197c7cc8895112640bc3e587f1109e1c2c36e86470b8a1b142d582ad03660b62304c9bf0c1118f622a83af07820de41b989031bd918260db822913f618f43558a0889630ebc1e0837906e6266c0db898c88ab0ebc1e0837903ae0dcc9d883550e3e) (ReplayFast.packedGroup 6 0x14e45c685250eaa25e44ba836d046a3bdc1b389e28bff04cc85444518b622a4435990b5032e2b6c1e486df176214bc5d6862b0a62221c40084508b7f14bc44190270e5916c636f8bb1175a065c359835b0702412c443887f100212647848b730b6216fc56d8f3313c629f441c45bf8c5614bc1e4845188a22c7a2d8cbad0dbe2ec40cb835b2096221c3fe91310dc22e9c2f485c723be3be41ba89e2832f065c37085b127622e722d8c6e1032e122e2ac8b0a867f00043ae41c38cca3d8a0cbc19703863f8a009d0b72632347c242848b006210241eb801323f601b42e182170b7d08d63288234838717fc0e1832987124d1c174886c838717fc33481970dce2c3437086c70d62070c2989099067e0e0c1ad87410bea0ca47cc433f8b622932194cb0d032e1b1c37085ff0386426433486e70d6a1ac444988910fe21f649968329067e16c62a8899c867f17fc0cb88910dce1ad436388930fe20cfc9964329961a065c29886e1149a154442e41c3a2ce171479486ad0cd23f1437386c70d6a221443f87f11e5e4cb416f87090e160dfc27883271f324824688865f120a2c2457185e302023d84809819d0af9065e0cb85ff071e460a0cbc6e103860dfc58686c70d66065c3f387e50ed214c484c8acd13b60ca409993110fda2a2c7848b6286531b1c3b490990a621f648818a8b065212c45b142ed9cfa3e0429841978dc217fc0e186df22620dfc4aa89590b622c3435a81f91e520e242048a8b06b6230c0cb819505da34446cc84e3065e0e8c6e182f506ea46c44ed827906d605bc6b14dc39ce63bcc0f484f9243d0bb616586b30d621abc35682e905da39846e18e729b330b2c75c8e6f05e6370c72b48c38dc22c340e1838915160d6c2ff837f0d8e1ad41d483a7051e0c9c68888c30a6242643938acd13b618a404d823106ea09a2461c6e1161a070c1c48a8b06b617fc8b385c51e5207e433486df2262255c35986ad110a21fc3f88f0905be2d8c59e81010206209459682390cf2072414382f31ec202f471c486d8d6a1ab4436436b91860f020e1c6e1161a1b7c8988f9103862a2c1b5836d13b60d9c76e41c38dc23e4436f9131161a0b2c1ad8edd05d20bcc17a83751d7e39946cc89db065e0cc453282b3056a43640e14f918702445454544b18a4a12c2554c54f161d08d68fd823486531ad4359832893570e7433a4329865242d44d547998d6a1acc1b687989397420429848dd8136194487645ff8bfe3e440a0921d11ba199455448dd8bfe3e440a080010dc22e544e58b0d173217a42e5911511ba2a2c4ed835b06ea3be2554c5ff1f2205043708001172a272c55489db11bb2c3431d86e1222a2a2c1c088dc9553394c32282a103df07bc3478693083217ba53fc6431f851d1e33580010e8d272e2ff8f9102820e241bf8b0d0dc20e3c5ca8a8b11ba18b431c863b246e2e6246ec001161a0d6c38986e10d8e1acc358872710fe12647848b6311ba276c1148839026614748388b0e91bb256c1ba8a7f1dee14bc56645ff91ba0e241bf8b0d0dc21acc554865b1f6a22443b48531067e29342a890a114e90cfe3b487d906fe1b9c58686c710ba0cfc2ff485d961a0dfc1ad8b0d078214c437386e10d8e1acc849885d0c5a04cc4e585191561272e3f689cb095a2d72554c37f0d66296c2a88b5b242e22443ec87690a62440c53e8ac6950f4c8c1d348dd870a23742a88b0d0dc21acc88a8a8714ea3ed444887690a62428452648dd8dc2154490b8b0d11221da41e085310e7e1b8436f88dd1562272c1ba84ad0eaa0d6c76e48dd961a22443b483c10a621b8435a86ad209e2aa498188dd13564cc49904aa9961a22443b487d90d662aa48f987ec95532c3444887690a621b842ab8aa894ff0dd453f52178dce3ed47cc865f160d0cfe292833e9f234ec427b8b0d0a561b8436392170dd247b42a28b990dc23e4499d8a8a9f231b7c2ad875709ee2c34295835b227a2214444888b0fe2141c3b68f2d0b8a06642b884710d2a0a3c1c083a89ecb0e0c1ad8f991f2244f24ceca751eca267291bcacd095a276a90bc6e10a8a2e528f6c6e90c5a172c8f64b9b882e4842586c6e10dbe2e6c90b81410a862c3290bc6e10dbe485c5cf921d800243e290bc6e10dbe156458651f38266440a8f1c62b0b9e19d49c7885b096e1fc477e51dd8e7e0002546c5cb0b8e2e6a53fd1fb1ec929a620683ee94b7296c2ac854314fe2a342aa8a68951b2a340008ff8a013191480451d781920aaa8e8c32d0749472619686cf0e15360614a8d80a3633aac6c384bb1d3d46961cd8ebea33f190c348868f09121d5a1e9c88307920f4a8c4c0011f1544e64e3930313a544d62e285aca26300043ab512b8a72050288ccabb0a6a2a9288bd0b514c521969929027214d1ed631f88650bba1ed2870c64321c1444611882a106ea46c2880cf95042217026e1c1fd1b8528be2c78a2e9e8f1c5c7a34fc38e423f0a1e5c40107953d9638f8f649ec71c7c7b14b2fa08a2cba553c71f154d43f636b91108a631b4c29847938e361e4a441c6d7110543de161931ca0df18dc87e485186e6051c1a886b520de2142879c027250940ee31b90fd037a40ea878c6370b9243f48d2907c8fa31bec3e84495882e125237ac64f25f5199e37a8666a1db122422c845d22f610b495091f6a1d319948fb50e18912))) (q (q (ReplayFast.packedGroup 6 0x8d40fad09913a5036613781970b9e020406c82e908ca2b640fa8b1a81b3020436382cb032e09bc17484f908ca1ea405085270c661c4c2eb85d50b0e128c1e4853105da221c442902f10021f8c87e870125a61fac42e84c10fe603640598073022a1e6407a87910f06246c0458467049628c23d4c5d70b9217541658ad312ce258c3ccc3c90946148c319853105da221c442902f10021f8c38092d30fd6217426080d90166045483144f9832e09bc2e4808109f22c54174819704de1724040846509f207d456944f989f20ba423280a1010207d457d44f98d5a19842e28fc520660ba423280a1010207d448c8d6e88cb065c174863304de17242e280810dbe1d1423284f90f322dac33084c9028214ac87288890a0e1d5c3d4479989f2199413785c508ca13e41748525032e20e444485070f321ea632191f70d1a05046d784710ae11e6604086df226113e60cb826f0b9e020427c446588ca09bc0cc814088cb065c13785cf0102119427cc7452355119623285c501021984264c00123ed11963a2819704de1724040843796d6153c58a43e996ea14d459042ef8a9e2dd2174c6ad0dbe065c13780810b922ea42e78baf0b8a07e481941f58dc2065c319852f214e221c40091bb08720f2404086df22623c2c20483d907b63c5400c806508ca028c6b241358a72150c57d40a1a76202040508aad04de04d452981970dbe2b7431991670b8a0d6c16f90810e81028604093b104de04d452981970dbe2b7431988ed11e244c41ad8741110e221481787f103ea065c319826f0d8e1ad435691670b8a167499281b30cf20284688832705d20bbc84e87108143459c2f18f29081e07e43308101020601b459682a5014208f414341f5832e020436f93b115ba18cc137813514a60d6c3a08887205e07d455d88ed11e21b8435a86b315b2173c99281b30cd235c4794916703f219e468883e9081e040c01085f3047a10d403182210a3a407c14341f5a76207d21f5c44d251904d68548c97010204d464b81f581024bfa09ac147157502061c283eb03ea020435990a10ab2155c54a813515390fae0fa843701021acc85085590d6a1ab43348fc511a611349908a470a3208e498e8133039a0dac4d341f58d8e09bc3738437032e0f242978531110a1f8c3f884c9110e40bc87e88830bae17542e288c710020fac31980810d6615142ac85570f52009c2248445016640ac01989071132242c47a81f52641132627d870d0226132221bc6df032e09bc2ac8799086e13e45308b19070e2bba3d4c41f0a2d13e60cb826f070a1e6409b866d108e0f2404086b30a8a050485085590dce1b8436f86c70d6a244c48a8911122e2c4c8b381f90b8a47042f085e3110644cc817832706620cbc43b8d110e12040427c901300da029481587731cea1ea40f448478dbe2baa3ccc0810d6642842ac8ac0886f1e6404041b98dce398209bc88d1f6904d613781970b9204d2040c551010104d637386c70d661ab442340818dbe02042ac8af88103065c319826f0dce1b1c2ac8385161a196c04088f911fa2bcc4da832922ce0d9c84c8a550b8a4c8c443888506d6299481787f1026a04dc0b982b3264a167438581b907510206586865b0ca609bc2ac85570d8e065c70f86b10d5e2b7c5798af504623ca40fc82a120e60fa41438081095a10da586c26f0a8a05041c285590d8e065c70f86330dce3e64849907f112a22441aa835b205e1da42988b0d136a23fc47d8235152d39961ad8383212539868908efc9c3f18cc37386570b9e370c853904b23c60e4c9874dc38cae1b9c443888510fe1ff43f88f2f0cea1c2c1cb920887d70fac6e0d0270a61211e4238fb507ba224c27287f1212926ae3fe89aa9b33096405882549ac7175c103932497170efc229488d911a231a5c0d02f11052d2e04d938921352c7680290a6961b292453b9067133111360a3844d23892b8e35986ad09c92b0636f8aa284df2b042a2826e95834ec41378a7d8a862c7a41cc525214d09be1378551107109be13787ed107109be41c826f0ec226762ac8a5e907309bc9d8897512f22a4441c8e1f16e520e69d8854f163d09be9d88197107218cc363835b04de256479d8b7292b315443f6c55915ed114625d8d8e84df20e41ad93b1032e18cc36386b304de2e341c18fb7264e2e0409991670b8a16fc3f68ac084df20e41ad81970d6609bc1c18dc1264d09be228866527621b8435886ad0002256456d8643091210bc8fb90e11ec6114c110826f081210542e185ee92b34ec4228866510720d6c0cb86330d8e14bc1e485bf0e5a1714443880112b2181c114844513c611c47df49598d8e065c9d888390c660d6c2df852f0e5a221c2e287130b0e459c5d38b1f0cba3c82482c7511f95230e24485829073114436f883917621ab47e587511716150c58e486d80ca45d242ec4a30792148c263445188a221744368af688a31acc850886d032e114431986c7118624145508887079240bc2ce85c50b8e459c588445188a220e636f883892ab13cc5a5490f9ae23442482c1970dbe2c74487890d2096387c1ad8a5e91872c5c436c55908a121762a884509073156458e47458d664282228c4510dbe1ab4335833f0e8917fe06684968b63150c55044518dbe2ec42d88a9108a22dcc41c8adb0bfe0bb241cc6df176216c4548845116e6) (ReplayFast.packedGroup 6 0x68e05081970c660364443902f04de22143f882df264a1ff443f87130102161c33a8673051e11c40d185250652213412287bf22710ca60cb8633110e1ff406c867308e21b1c817859d077e02840d1826f110a1fc429282df0102107c22986511f5644e20d1c26f110e1ff406c81970c660ca433a8673017240bc992820503ce1a8405086c70b3a0f1c01388850fe20b7c43f87e30e2602042c382cb07ba0fa43b9879f0346117c42641a3840a09140d181be87d324ac98183e8865309bc0f386a10142036444287f105be1f8c44387fd205e02040cb82cb0d8e0f041ee891b0c6619d433980b9264a08142ce83c7004e11943ba880b08fe13dc19443dd89f6442c38843c181021494576808126062bea194c6330cea19cc05c9325040a16741e3802708ca4abc3ba87730f22202c3cf847f1f5614ac0df84c3001e03d20f3c0a1032e18cc06c86c7110e40bc2ce83c3078e4c94013826f110a1fc43fe887f08ca1c4c040858705964014384870b1e5a13ec2578d631586069419481e71f4219cc05c844d07821c2427d82df0e2610dc1ee93031255113699281a51ac6009c00287730f3e3eac0df44378e1213ec38983dd07d3153c49d43dd8ce602e40138cf50ee61d7c3cf8429037e091442643c188fe246c800432984de22143f880d901420b7c0fa82f483cf07d4443902f0f7a222c3b681970c660364363859d078e0bcc13788850fe21c2c38484fb0e2640142578ac30c06079c19384bb01420b7c43f882305ea07d404086df0d6a0ca45a18d1103f249cc3aa8d7c86534c0c17bc6590c02020457d84370652144c09c8a6285eb020417a41e7832e036499281a504de358c19380270c660b2c35a86ad0072078c0f387ad0f3a1e8c3b2911f06ce0a4c12b80af07520dfc18e42f383ea020417986550cba2c6a179c6c7032e09bc44287f101b2221c81786330dd240142ce870909f602841e382df0ffa07d404082f30ce60bd65a4930323550bce13786e901b2221c42485b707ba16e444287f10d8e1c242788197205e41f46b1932501021acc35690f301723e842728b488143065c31980d90d8e221c817859d078e4c9444287f10ffa212423281f5010209bc56c80a115a61ba432a8fa90e1219d433981fd09f602e487941f581b2065c1798465032e0bcc31981f501b2020413786c701422b4c37482f5106e21bc43f8b1c85eb2034137808103ea028456986e905ea065c179863301b21b1c35982f7155a0f0485388850fe21c242788ae307ba16dc32e8aa48783203447888ed0e260fac990888f14a62a9420f865d0f9216e411481e3262e26c217bd1f515490bd617981f501b202040cb928d214e221c817888326290bce0fa80d90102065c36f86b515ba220c41b882305e60bd45ba8e7d07be04cc83b8a9285eb1acc22681f50dbe020413780d9032e2b74441902f10ee0b7c5a782f70cca0bd217bc6e10812185c57142f584de065c06c80810dbe07d456e8883205e21dc16f8b4f111e09bc363819701b2020436f81f515ba09240a08883205e21dc16f8b4f00020f2407082f50b02390482d817d1ab10bd604086df15261ac4357819b02a63b8c1ac8cd913c90bce36f808104de065c06c81f515ba220c817887705be2d3c31282f3111e2dd2124c883205e21dc27b85291e5a1a847f741f58e8a07d4312861b0c860364040826f032e1b7c363824916ea24f431982f50b3a1f14817888510ee439416f814122622cac24484c908b2438404c928b0a02066c46142f5810207d413783bf05ea04d40a042f58c4a190c2448452849307d4312864301b209bc0cb86c7225612241798b8b04910bce04086df27290926319912d107107d632180d9010209bc0cb86c70d6a1acc35886af0d5a0bcc27c83e903ea2bec41c8887110a21fc42487f110460b7c57682492396107c30086270cc210dc37491e8849304cc09c835114c507d60cb83e90c661b1c36f826f0102036417984f905ea161c37086b503ea0d442a7848920a2190c53d913111ba43b44e9914d078208a41b08d53110e3bbc230846b101d07d6099819707d218cc36386df04de020406c82f309f20bd424490510c86161c0fa887710e240bc3b484b1264a167483390a720960efc25f89d32262114c22e8249083e45340aa880f1b3e11ac69141f58d8e1b7c0cb826f0102036417984f905ea0fa437082f70f8a22142a7913111ba07d217bc63309124c942ce81b3077e11740aa815105ee0c9c38884f12262230a1f4c6df010213e49cb42f582820bd41f444f98d62070a17acdaf028218cc872852b110e221481787e30fe24c94796871103661a841938b5509850bce35881c30dbe02049cb86c7032e09bc04080d90c8618cc1aa904b110e40bc2ce83bf09f212242eb82f50ab619b482282f308a50bd61aa904b110a1fc4443902f0c661494802836d06ea1a8c53d89d307022992179c1970c66036436383552096221c817859d077e11748a688850fe20bd421c826f05e618cc2ce83c7264a009c384870b09f612ec6b18d9d1a4200d4056900285e709bc17a82f301021ba421b86ad0c323f1435a828b21ee3eb40ac84a88baf10bc22944f9832e03641aa904b110a1fc4358808104de050479686e909f23d8c3308543162913e61378141010204d2232cdc111050ba61ad8a5284972a4c41c8a7a846b)) (q (ReplayFast.packedGroup 6 0x319455f928c922f275c2c8896524ea4b3c883491593ae172493a86c10d6206cc48a89170b22259430a861d0d82163c30688f1037a3da44f149158b3606cc5c589d7184a1724634859116ee259493a87590c3a1b042c7860d0b261ac4548835b122a0a841be82fd02c22afc93f928d07b232ea48ac1b30b22259430f86c10b1e183435882f9191a23c40de8bfd13c6036c48a826a98d3172417a89d7184a2ddc3ab8c690332047c6294c699fd2410a612cc250eb125964b285c912e917662ec8ada9853093c5e34c258b8a2e8e306861517452eb64f185c913bd275e2e2860d0eb218544eb8ba3a2621a3a4ebcb8b22622e8c2c889690eb2171430686150d1a033410f861f0b1e2eb4655836506b6275c478830921c6296c2e48a90975b259c634859b197e2ea6208923893af1d642e2860d0c2a1a3435b86bf0d82163c2c886b106aa0d94478833713ae01b480984170816336c275823497471d642e2860d0c2a44c4346858f0b222e545d18ccb0b6a31dc183830d04ee32cc612818b17e92e8e2c7895b12ae033410f86b70d821af42c886b108163ffc7fe9249048125a64b485c912f12e7e0cc83ac971b4b3c1a84b8b8b1e16445cf8ba90b922ec25bbc6b70d820c7c13a914896ab492c61d4b2b8c3e183458ec2a104cd2c5e9ae8b9e96270d7462d4b0d98ce093c5e84ae7973e06f44f24ac1957e2d8a235c61d0c1a11aa55fc5950b262b9a2cecfc70b391d66560875900022afa560c75b15812c0630686b102be1cf2560c58f0b2217a45608758814316442c980a0957f28bc2c88abe95cf482c7ea4ae383322df2561d22b18a12b062c88ce3157f2afc2e785c7174d2afe2c7859126aa2e72540c6c10d620bf42c7859119c631a464d8c1305aa23c24d5c6b70d8209e413b831c932f09a40ad899598f2310c620839d187d259e2c7859504b6258e10c81da925731449388c3e922f0db417c47598eb2290448b8a8f0b1e2e642c88ba30c1a1ac426485c92172259a488c1bd13c11d6648b8a8f12221d64165858f1732165485889e103be0d8c0de837318b524462c785911221245e2c78591122e24462f48910922f258c49587590596245c2c78b990c3a1afc2ca90b113c2077c0de8c5918b61dbc61d81530a3a26ac614476f84520abc1d183990ede414a4b1ca4112c6265448883790eb124462c78b990b2224445d149958b1e16442f4492b922e163c5cc8591174624ac4cb899494d70abc36c8229037a414c82382d894bb31942cd8cba947f18742c7860d0b261044518c45907b126ae09c8b6e932f163c5cc8591174613242e4896721620de47e749958b1e2e642c88ba312c617a426485c90b1e2e6430e86bf0c3e18344ca8b7f1482319c0de89e12162099c5d7809b02b2337428e8ad90a4e2dba4cac37912cf1d545174963922e163c5cc8591174624ae26485c90bd232a248bc35906b627848588bae922b024c7d3491381c649da488c4c90b92338a3acc0010eb1241e16982d51cbd23f694488f9882e126a47ac41908c123c65218a3b0b9228fa44cc6130c361a3a446c66520ad220620b90130a1521d689b8884908f385467b824f1c4920e60a082f4901f18ec3a0480d9c9a159c78d47eb9c9a3c7c2b78f1a8faf007c0fb83ec8f9315b42b58f188f7f2afc39647a98b563d223ccc9950ab200042aa854f0ab2265c4cc860913491d1e25286ff09dd1d166b0846d1e211c0636491ec8df31bdc25286a08a0b015c02985048dc31ba443a46df80a6015c28443bd877a393a354c6c90c5a195c37386a90dbe0e441c991d88dbf1aa4364862d0cae1b9c90491ad13562252354c62d0d92370c3a046a1807e010c27744f9a73a13e234fc5570ab22b9a27cc4f9151e1a6e2ac8a5c89f313e434d8a810a86297234dc4f90e7e29742aa8a6b0cfb000430444f9871a220427c8a6b0aaa297227cc6f714ba13e42a18a808ce714e42a28b7289932c5c2a184c88baf1d6c37a44fb9dc2365425d8ef0899313ec5d682f5071e13222dcc5271fa516de87b85a50b8113ee2ac8b1689931be439f84c889f31cfc3a344c98e8e2eb2261c7cb228512c620583ee85eb4ec417a447d80261c7c30e843508f912be25086ef0d3d11ae04a845a88c316442c785ee88bf004c226c3790cf910de298902721f90fae114836107061f5c1f5869d1e850fae7cc86990fad0fa6316872687bb149c39643c1843a076a194c42d14fd0bde39990c90ce90bd65c6855916010bce03c802085d31c7c6dd426f8cda1d6a125c6a90d421a6c1ad8383048b45145bb91fd0e4d08d66d78b8d09e62d320fac013005e00b417e41e7a032405a0d1cd93097e3b7a0cbcd4d1b9605d47174013a762004a06cc6511f25028620783ec8103191487a40138102004c36f93970e8a065c36f81f50102004c5d7826f15ba4dfc5904013832e028441c904b04de18cc8728141214e0d5404086df0d8e004c946893d12720d6c11a824a8027065c06c84650142412c85380810d66004c1f582e880271acc0cb80a104de18cc872814103ea036423288392096068c1aa80810dc21b1c356930321320d6c88b90b5134a29c4009908314b5068e04086b315b22dbc85a835b151d02860fa80d904de22143f882df01420bd413781e70d420bcc05080d9110a1fc416f887f1046068c32c83c10cb2020417b930315d9) (q (ReplayFast.packedGroup 6 0x17ba290c61d0c1a116222bc61d0b1e18342c884570a4217be2ec8acc8a43021c3ac85c50c1a18543468753216203240a0858f0bde255c4ad8b7d157e2d8c2908bcf199e10fc65d45ef932e29720a0c58f0b2a258a064c5c5010e1d6430a860d0b221a3c3a980c90bde050448b8591174e021c8588bad0c6e25a44b2861d0b1e18342ca86b10e7a0c8c55f837311e2077c5b98a910db206f41148c650a42176422d8b1f077e3d1c41b85a0922f03242e48591010e18348588bad0b1e1ac439e837306f2296c45888f08bdf0bd42e48b848283183404386b10c2a17143ac868f01921cf42c890b1175a1d4c2c7859502be0de447881df037a315c6328c3b074615ac62c80d718c5032606481410b1e021c3ac85c50c1a1854347875316fa1ac439e815f0bde2b8c62745ef8b1e256c4ab8abf0a3e2d8a064c58f010e1d642e2860d0c2a1a3c3a980c9216216540ed81df00ce086c0cf8379132905062c780870eb2171430686150d1e1d4c5be86910c3a050422d858f0c2a18342e287590d22021c347875316fa050424392388283163c2c98acd246205045dd8c5d088631920a0d0b10b1e276c4ad895702822f3c2908ac08283093c63f84431909032604390b10eb218542c7860d0b221654032806303b617bc06481410d22031c248848d0196245c4ed8b7d033207ba48bc58f0b2601941ea85952162018c0ed8591175a2d5448b83a1074648a48928ae706f2316a573c59b1851265e135859b087a3182135cbc7088232da0a0c2a50eb1032603285910b1e018c2f7808721621d6430a860d132e05044ed826b01920334628868d0ea62b9c5be426b8c2a1834135499780ca16442c780630bde021c85887590c2a18344f1899704d71a441358c86932f01942c8858f00c617bc04387590c2a183406480cd18a21a343a98ae705e9050603285910b1e018c2f780870eb21854306899701920334628868d0ea60504573c0650b22163c03185ef2512495a4cbc6cb00ca16442c780630bde021c85887590c2a18343488c870922123413589b10492276220acc3f049a310a135c58f0b2a018c06381db16190476811836906c227d2043d131010e0474671408784d6021c3ac858f0b221654111921b0bde23d420d8415223a499c36086b11eb62b9a20ac22311ea1052452c357152516fe1b2835b13e9105630a860d22621a4a135c5950b1e021c2df88a5066a09ac0ed82e501021d62135c0870b7e229419a811d0c3a163c306859104d6265c8948b130bde23d420a8457163a27945498add06b22f0c64f843f19412c7630e860d08ae163c2c88b1d18b62f0c64f8ca1087e26c41278c7b24ce32aa58ec35b06ce2692589cbd118ce32a412989e506b626924cbc087023a265c89885910d622c4c8c28ce29627163c2c884132476338a4cbc997147f28fc91c4997a262265a573d2330b0620e2135c5bf114a187c306837504d5265e91e8c12914b021c08e87590c3e18345bf921b163a0df44cb911b195116fe3ac86b70d820e24883904f0b7e4b3c81c88ac8b7f1adc3608389209e441c04387590c3a187c2c790e3028e4b3c5978b7f117e25f44ab893911da06f482441ef977230fc1278c3a810f07bc043913119110f0637492d0810f07bc08e8759010e0f04628868718a50f06573839f19321a1c64d41f588361182043c75905420f0493a86c10d6216fc1be81f505fa055c07b81611356021a2dfc35524ea04743ac861d0c3e163c1c4910721c64b3c597897d117e255c47686d50c6616fa0f7c3c10eb207bc15088a516262cae0a9910696271b04358837d02ba0bf2452c75903de229415082750782047430f86c10d620be41a7899722362b9e65486871955265e2c789e5132e2912452c6b107821b043ac81ef0d6e0c7408e927516ee047c7f482a315ce0be406482a113564d1c452806d20262c4c88d89e506b22a4a589c3f324aa32a462d8c8d18d62f8c650841b004e081c0d081e5015a32943ce811b0ec92b9e36086b102be057417e838916560df20f7c7590c2a187435f860d22621a4c0f78ae70aea145c964828a914b25f445f88a51efd2b9e35b86150c3e1b04190811f033e02f414341ef8c2a163c306859103dd2a066428c65049e2f3a4cbca9315ce2c4a1e0c11d0eb20f048b9923f0c2a183454043c18eb2163c2ca83c104320a840ed43c18d821ac45c582fb023a187c2c7860d0b2a2e8c4cb83c097473264643839d19512e2e08e87590c2a163c306859512ce0dd41e08a818d1e1d5c9158c510c2a183434785790d21275e017861f0c1a09a40e980c700d9245e62b859b18fd24562c8859309ba0fba08ec5c50eb22e8c4eb811d0b1e2e742e289152262491248ac58f023a1d642e289d716ee048c48a8917054a3ffa48bc6150c1a105c48b491585461d6208ec759184a0a8c2c88915174e1d642e289d712ca30945c5927516ee2ff430a860d22621a345409243019a04749564bfd8b22259430a861d0d82163c306859512ce08640ed8bfd06b63da452d4bfda26232aa48ac9d7184a2ddc2c8896524ea17143ac86150d8218343588c69122a45cc4b3821905f604748098917a2621a3248ac9150b222e2c4eb86c10b1e1ac448b82f918b60d944784917922a2e2c4eb8c2518d216444b292750eb21874360858f0c1a164c358891705420df417e816124fe) (ReplayFast.packedGroup 6 0x82c65e8c7f0d1210642f641e58e96079465d84b924da32e23a5ccbf03ca15cc4d443338af232fa0fec153188d07960f287a3004a1eb46368039132e07f463f81ff0666311c0888cb70e961e5c3d583a104861e3c64f8bc70c3a18342298159017630b40b78be6866707f463f81e50f461eb463689970efe18743068a69178e05445808cbb08a63f5425c8333202929a6044878f172a02423c7c58f0b2a090c127913f18b907f60f287a30f5a31b44cb877f03fa2f9c3c78bc700e22dfc623808b048605045348c5c96ff07f45f3817b195e2ffc1848c1a8f1f07f45f3878f02b230b40af816f188d1e3e2ca858f223a31740fe87ad18da07943d1878f0c2a187c64f82d724d2090c5bf8079185a035407a810918360c241464b7f8c3a183422990a492231874306825f173907f63d68c6d03ca1e8c4cb8b7f0f2e2444623811103f92e561358cba83fb31740fe8b9496ff00f410f81e50efe163c2ca802f16fe076c88e82cb04862f1c8ae9263021230b44898c1a922307943d187ad18da31744888bc714d329a464f825324d129a65e381e50f461eb463689970efe054c6168cbb04d64a5a488c15f1746244464f4997996e163c2ca80b9015a02cc05b8c7f17ce2f1c623815f223a2e8c64f8c5d1223090c93447ad8f2e32dc3d680b9015a31fc13b8be68f2f0fcc3cb47ad8f5a0c3460d80d30212265c0128a6920591eb61838caf061a306c3d68c7f04ee2f8a3d6c307195e163c1028c5d06020b941c98c9e83cb185430f81e5061a0c1c5fe8c1b195e0a240bb8183188e4ae461643f987da32d2120c3f30d6e1b0435e85910d6232e41fc924704811e5e2c785912476497a3a5c58f0b2219b433885e91979079663680390f5a009435b86150b1e18342ca8797007e0c24090874b197e300465e8bc3040607a42da8cb503ca068462e802f16fe086c0ed82e521621d543ab89112026103465b86911972447408a8bc701661dc2600c615197e187c2c7859124ce0a123cbc7971836042406980ff14d3132c2c88593099e134c65c8a6919692ffe0c6926e97fb09d41868277195e306c5f1c18b17cd2f7e01c82030ee1265e01c803718da0c3460d41e3997e078c08381170236311c65c85771fd1078e0f18997040200e42c78595172a050488e8243178e008c3b887650efe1e740f2800b01152e5601c8c5d24c2068483a49978b1e16441f98cbf172a0fcc65e925f132e0334345857309352f0e1f9899707f62eb648a8cb48fa71b04358896705f645ca3d0c0d320c50cce65c8577197d078e1008bad18ba06845e18c7f03c61e740f241e38f422eb462e81e317ce029c0568bc7196e0ccc5f18c47014a32fc2bc868b22f10cce121825f223e0b4464f41e397c6311c3d081e30fa62eb462e8047040209e465783910666327c16a815d180d078e5d68c5d065a078c88f8c1b052631fc5ef8c4717c70e64054926f195d2f7e05283270b1e047c5ef8be7015a32dc9788cbd0e0e067c2ba8cb897bf047c2c78fe9229a2f1c0598cb725e215d42bc9244975b2eb463f8bc3816a02c41ce8c47178e057c64f4bad864e1b042c785950d62259c88e9173193e2f1c17d839f0166311c65f8cb7024a15e47f441e3864e078c07e9148974718743068b9d88a602ea5cac2210d0e17b25c6c3a318fd09061208cb49717094c88f4b85815202d45ef4b7d8b92171c26440dd81ba05b40b78bd4965f19d47cf83e8963b300c1d18c00962704b47f440dd982e06045ec402d805a16542c9807f01ba0082586cbff18212b9e2c785931a160f62571cae319852b065608c4895c733442da8c70958330f42da8c50948710e41ec49d793ae303425f8cd493af12ec25b8c0e935332e425c8cba932f10042038cb892f316442c983ec92d332d42cd8c5e92cb1834358873c92b715cc28549118c1a187c932861500da0aa496d89d704c923d610f934e8eb32d5462845859732244452042498c3e1b045c640c9a0de26a48d94087810e183435887350eb2021c12488f50192256c2c2896388364bd403384608b0b0324124895b0eb21a1404390b10b1e164c9508759049223d441c80c90c3a1834358873d0646114c92083732246486c4b181531faa25942c28cba92cb259465b84b71999259689185690b0a32e24b1d2270abe312a4adc6150c1a1d64348808711ea20e44ad8cd71b5e25e44ba8cdd157e147c5b9495b882e142c097812d15850926064808721621d6430e858f0c1a05044ad87530d0e1a2c41c896513c6276c365824909ee258c4d8496598ce163c4b48965173a06f452149659072163c4b28a3b09ee0cb466b80d7193125960de896492d3183419149658d961874306824909ee280c4b1ccd72602114a4adc521010d245e20d84568b0b16442c283c915b626c45698a030dd246a22c2c5850b1e16445ca8b9d16c62a2c51d86e90e2e128c157912f1e5923d63a986150c1a1ac4478924f0d2523c630a860d0d1e1a4c64485ef844623d222bc22108c1032604390b1019205043ac858f0c1a16443588457160214843a9868b0e7a0c8c0ac816111e217bc90c8199107117be01586bf0d8216542c98fcd24a20484029812f01da008441c9239012a49042f78c4b188e10f462745218c1a1ac439a4457810e03243ac860d0d62115c345873488af163c2c984570a420f622f7c58f0b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201e9808c4f17f612e462647d39882314438387d28f8731443e18c41041e2ea462584050b1e16542c99301189a046c38387d3223a05045dc824307b210240598439189200ec43547d38c2a1834495869109911f0e5d4858f0b2a086c0ed861d2136027a3c3c0750f0d1e9e1118f728f0f1e1c00244578c2a163c30685910bd2115c349478797ea17b68a68a3e80eb00142c880751ef648e4208826a80eb00142c780750bda102462445ed800a2ea400285ed0f0e05440c38c2e8f2f1e0c0454075800a01d43cb8ba90f4e1eb60ad87868f4f2ea46059301199a12e466747a3823e067a23fc58f0b2211fa3cbcba9189511fe3448f3c80eb01d4627807508fe00123caccd509a2308223fc47108fe1e1a3c7c86d247111fe30e861f0d82163c2ca86b102a22c040af815b06a2329c607809f213645042c7859503be1e54632407588e20fdc002807508fe1e1c0a8815b17f21e3c91c479585ae27a45088361130d1e3e20984b918651e1e30e858f0c1a164c518447f984e1e3c05684710c3a163c306859308b22ee41ea8071088202342098787189a1f0c2b4847e8f1f03540c68c1680eb01d429580750ad21afc30e81330a3a163c2ca878f15e22be48588ae7136a281c0ef81bd2602318a3c7c51f00e9027e2c7859307b101d62c7859314860fdc056807508fe201c3c4809e8f1b18cc3688fb68bdb163c20445418a822c8a2cec6d10c661672258c4b1099a133c60e44b1998a134c60f43f9823e442206ac03f01c60352135c46908da330a0f1c40d122900160f18c47000a05cc616400583c6311c0028c07005a05f45f341e399760014603861d0d7e187c360860d02b6053c0ae851d08b630b464f896506a2078c1358333866614441ad8a4886672ae409c8a5083c70ccc0f143ef8d6e1afc01f804309d503fe30e860d0d6203fa179cb531706147c5b4424184820bd207fc15b02ba116c07f4261807a436a120c58f0b222de20fec0db1f4d079634285e883c732ec0f18c2d0a22187435f8517000a301c2c7860d0b2a1ac40f290b106461cf40ef815d18ba311c2b081fc83cb187430681e508b632ec35f8517202907f65a88a1f037a27220f2ccbb03c630b4288861d0d7e145c0028c070c3e1b0430686b102b605846238c9f06a21cf42b08a7306b62d5a0f1c005180e078c0aa8bc683c70014603861d0d7e145c65d860d0d62022422d815701ff1cf480a402d807a00b2068c5910b2612c203ccdaf09f9001600281e5191e03bc105820718fe1f4c62e400583fa32dc0f28c8f0226001460d80d301a22f1c07f80f500f202e45bb8c7e81ff0794647858f0b2a0b2c16a82d318ba327c13081de81a3001460d80d3006e07f465b81e5191e044c07780250b1e1654059807901ea0b2c16a8c5d0fa648fc0ef8c7f197a497c2f6407981a600dc65b81e5191e044c01285910b261e343c887950eee0fcc1fb8cb507de132c07f400583fa32dc0f28c8f0226009401f824107f21e440f1800517ce00d43b8877f00f2317416a928701ea30b4068879701ab16542c9802b05e501e60fe8cb703c6009412081e5191e044c0028be7006a1dc43bf83f90f2200fc2ca8593005e1e3c16580f501a203540108c2d00f21e5e5e38b9525611e3e0f280ef0fa631fc01a8c8f022600942c78595247e077c65e85ed8486494a002c1fd196e078c1fc8791048200fc0f28c8f022600942c785950bda31fc0028c5d005e244c61680d501ea0b2c1698301247e077c64f8c6d197a090c1308bdf178e1dfc3a5400587f21e442f68c7f03fa32dc0f18241007e07946478113004a0b5494380f5185a001400789130ee200ac3d18bc7049e06fa2f6c1e51355078e0f28c8f017202b463f8be703c617b21fcc1fd196e1e9c1fc80b9015a265c63f8be70bdb09dc63643f983fa32dc12081e5191e044c01286150c1a1ddc01d8039006a32d46368be707f210342078cb9197a09dc3838c7f0d2219c426443f9804a07f465b824103ca323c0898777007625e465a424187e6100c1fb8bad197107f60f28c8f022603bc01286c10d6217b40fe8c2d01aa0fe416582fd01ea1f4c3c88c7f0f1e2f9c01a80ab0eee0e8c6238cbf019615e40cf812d023e09023c7c1e501de1b0435883f905fa1f4c63f82fb191e163c2ca80c10746311c65f8579033e0dd403381da87f3079464783f9188e2e341fc8c4703ca323c3cb878f17cd1e5e1cc8279195d1e3e1fc8c4703fa05bc61643f983ca032c1fc8b77023e0ccc0cf43f98f2e31740fe8c2d01aa0794647811307f203d43c8878318fe1e3c5e3824f0e951e3e63f81e5191e057c3c7479783fa30b406a81e5191e044c1fc80f50f221e0c077858f0b2a1f4c0ef8c7f04861d2c5e382610f1f0e7464f474b80e602c404543f983fa30b40f28c8f0bda044c07780250b1e16442ca859305aa0b4c62e8c9f0fa6077491f81df04c231fc0358cbd04862f1c05892630f0245ac1fc41fd83ca323c3a58c4703fa0b4c0a98c9e83fb0794077861d0d8218342ca85930d621e3c5e3879718ba0bf40fe8c9f2406094c450889d241632ec22d898b0a4626123cbc74b188e1e3c0f280ef0c3e163c30685950fa61e5c0ef815304d11e5e0f286c101de1ac417d81fd8e9607f23c7c74b02a2311a3a5c1e5191e0e641d18caf18fe09d40f18c6c8bdb163c2c881fb041e) (ReplayFast.packedGroup 6 0x16602d805900ba017c024431f863e09d41904497806e40b220ac1bd10c90f3e31f85ae86a3161c7fd4347830a349a19ec23b10a10986328826684133c1c6d084bf1d9507964428fa48343420438840b78dae3fba055d06f06ba28b2052c9cb05bd0126024804700da4ec40559303014a234c2ac88ec815702ac2ac8555125102ae48c855711e502960528559111e33f430e88c502aa22cc0db890c81530abc36d852f0c7202da052c0a92762021c0aa88bf0db633f446680e1055e04cc052897d0a5e18e405540a5814a255c1c080010dea25d498588ac82ab1bfc00982b905d103761e48f3e816f0d7c4a2834681534ec405440ab86be1cb443f849907020d1a054c0a90ab2151448040a99232150c4a340a58dba0f3a03bc7e123650126023806d276201242a8855911f5012649c854f1231011e9d88049123a4ec402480468097010401e86250c320a32024c0490aae156447b4049808600fc37f84ef094a15442ac88fe808f010c01f854f0aaa24f43a3892c805718d48e34003805e0014001802b182e056c61084bf17ed00ae001802f000a0efc30e86bf0c3e1b0430686b10056056c0aa8161184e313c39e851d18860d44024804b1896114c056843d17b2011c07b807714a20cf4435407798860d9429289f8809700bc001802b02b601240aa8c2701ba16542c7911d000a0efc0ad84190eb21b040aa861f02c20d44621860d0d621cf42c88277008e1e3c56080f714b628d41af8b928093000c0158155005e056c36081610d7e187428e8c4f000a1adc2c78c3f015602e45ec8c4b008e03dc25b8c4d00924964180832080931834358873d189e187c1328c3b082a46442b98c528057000c0178005005605445fd84bf189d00ae001802f0d7e1b04076804700921afc36080ed00ee000c01580a50c3a2c0428e80a9015a02ac0258575082e02dc20c889d0342060461a41a1800a0efc2c882f3202a11ac7d38043161a12fc00240b7830230aa054c005008e2f4c25f8bee80ef275c002404b830230c2024c0dd184d011e01585950b260982001c0a9016201dc0018c83000a12dc642400396ee068405480a7005e0294023827700062f62023cb7703ca106403b80b701a2068401780470096012405280050412000c6268c3d158231241d884d107ca1e6c3fd800f250108265bb81a1005e02940018c16816f1adc35f80b709d507960f28077841202a4059802f189604b40d08076841302940d0917d082e068405480b1005e029461f849b0d16314a0d0c0a90162029c059802f000a0efc30e860d0b22068424b82090aea034460b8bd9187e3124627841904ee134c2218ac108b62aaa104c0b3005e082224bc2090d6e1afc3c784ee8413312c2bb8cd283431adc35f84e9015202c405380050342079424b84b1041212dc61044b1800a16445f68c83083209dc2588cd518e6110c5554497800a0efc1e5c61d0c1a116a104c0b1014e00bc002858f0b2208245ec8c3f1892106413b84d115822aac1e48b36841300142bc84b719bd079605480b3199a001425b8cce834316442c983f0816f102c92340a9976a02940c2818d176e407c5d94077814a067a017c0af015201dc92e8bb3005e2ed496e816d176d00be057807703ca497420c8bd101522ecc13b8bbd0f1e2f242da802f007a244c05b402f800a163c2c8802f129a166c5dd40b7815e01dc5db8077015e07940548bb304f205c45e24077816e01dc0f2800504120efc4888ca104f20e54658407783ca02a403b81a104ea2f941e580d502e22f5a1e5cbe502ee2f520d0c0a900ee06843c78be9000a079420c8bf30b2a163c88e8bdb0b362f742da83cb0c2a187c5fa868b11ea42c4146838f0ea90f2e5f68bf30b1e16445f087071721068605480770f1e2fa400281e508322fcc2ca858f223a2f6c2cd802b014a164420b81a1113a2f742da894f100d068620b8005015201dc3c78be90762079420c8bf30b2a163c88e8bdb0b3600ac02580a50d6e164401f812300da084c5ee85b5160e06843fa83cb0872488424b89050ff6021c2a983e4834306840249280913b0104403cffd16ed01de03b8fd103c91e3e2c88593258d11fe0b98c388833106423f41e5970a45343c7402d8b1e16440f24005800a4c0401647d3a56e1dc23e1c66d05551eb611189f28f2b163c2c885cf0b96253a0fec03f03f900b60028ba900591e3e05a80af177d00b601681930afa00b492088388f0f00ec01c8c6e8bdb1e5466342e7a3ba1d52104c0b717d5043e66b92791991023e64083a3192100b600285ed005901d603b807f02d100c659d8b410b96172459c402d805a1e1c03a800517de00c45e9878f0aee12e45f6403197521eb2016c075000a163c2c98bd925422ea462887c318760824013803d0062312c2028807260231340168c3f12561f4c05c808f0f4a4b9460b80db1f4e01dc0f7830d187a447c04fc2cb1ef9023e05c880b189e4c04626858f0b2615a45218482805b312c01680b3177201dc7e8402d8f8630ec13b8c3d0342201c9808c4d005a314462584050412009c01e80310b2a164c0478bb900ee008406d8c17021e4a0a047cc3d0072309c6288c4b080a30ec10480270b1e164c039808f0ee21dfc95583d8811f309c0398c3d2602313408d810f1882305c04f84391efa0b2c173808f04a6310a435c2791889)) (q (ReplayFast.packedGroup 6 0xe54759425f82c6097c0b24b938c5a479c5f34a8d951a2e945c94be78daa0fa24ebc01713ad2f960128029004633aa3c4d20722be1e2220ec19908392f8e1cc839f1da92f8633681d708ee3a82495ce3b1c560e4471947598cda16442f4892a803b006400e41ef8eb207bc4dc49d780360532076c0ed13ad2f7e0be8d2496f32de41d18d2896af4b6401041df96ae077c3c4c5950d89029e0538789229d084e020821300d92f7605e87a297b738946a581751b8d2f66712816d1b8d020e041814c918b23146ab8e3f02ea37525ebc613047208c49714bc98cda2f2420ec41d05e92f567128e8f073e3a0a0c0cdeb1a9206046dc4bd39ac205d46ed4bd199da05f40bc8d1c96f32e8c5bc441d8b9610725e4cba90b9e3b025e3c219043e0bf25e2c19b033a01b2597c62d0d922cba5e1c60f0c421162368d04b0da244b25dec28f17792efe7028e4702da376a5ded05f07420e747174bbb9d8e0e8c7234bb9847a41941434bb786f21d725dac5cf0b8e27725d9cde302ea359a3cdc3350f352eb62ca860d0d824b8c17e408381060a1a5d5ce6f03fe3a0a5d4c4c908f611dc55041a18d920d9419681a10e81233626c88cc974705cc1a3cba3030e0d1a5d1cd35031a369a5cacb951746346c21e8d16974710fc2208f0a973b352c6f981811b8d2e567828d1908863c6a5c8c46908c635725c6cde1097e375a5c2c0130b221bf48dc4b838462163c3258626955f2abc4254b818432096c1554b7f835a0762389c02524b5039607291f086931c4c1a44b7b97021f725bccd371bca05d46d44b77837a414c81b90fc81fb03f481e816d02ea34ea5b4c4d906412d5e0d781de8db71b5c36d8a3a907b19d441e8f3e96a737cc70286711c152bb62a1853f15d915062a291da83cf40642a081e716b1276e37391c893734ec44dc89da96830abc1ab834488fb10cc23e49b98ab226e2055c2af01552cee36587c50fe2167c38581b3064e0be259cc4a308460f2487e8b37107e158c4018444966f0f247f590fc902f2df440b919a8877195c114829507060d6435d82ad228e215c21d44af8db60abc257428d8cd208ec1c481f9220e4d2403f828c965b01a4862469d8cb61a724afcfc512bd0d461578350964717742d44a398dae1b6c51c4a2b87720f5a3bbc21f0436098a0d5c02301621dda0a5c35f0295052602081ab14e5012e11d91070712012c0a449a985720be2453c025022202d43b248a384320be2156c2290cae0a5415693448b73108c2dc852723dd03be077832705f51dbe07c82fc80f701ec04e41f183e2178c6ef472b8db206f43b789a912720e6c81f87c68e531244844469d86b60e0c7cc88910fb21da4394869d0e55226e00086f48fe7008c0148523084618bc84587f281bf037c9b24027804e009444d88a711461b641578a2b004e00a436c85a08fe7128c3f949e785ba411c12c41fd86ca0d6c4f3405980b207f2586c059259d092602c8248957f016455f488180b2220223ec05908f91ea602c87a895cf01648464ad580b22cb22d5c0590b55213e02c884e895701642554ab980b24dda555c0591eb129ce02c932094db01648094a6b80b2402a11bc059046d29a602c92de857f016415f4a5180b23ff2521c0591fd928fe02c920a946301646044a2d80b2488a11fc059047d212e02c884a943f01648304a1580b24172421c059108527ce02c8fac93af01647d349cb80b23d9a010c059004101b602c806c89d7272c2758ea5087e3a72275c44309d5272e6838d03087a340243ec6d110f90ebe38e83ae918b3d440c5817b1b7104ae09588c48edf0d643b749ab824a3fa20f3c55b03cd22fe05988be93530d74535485d8dae21721e9c63507a524d61ae8934932f18d49c849118d962442480c0131eb9203e08489008b5f0d9c40744a98e9a16ba194c59306510b1616284a89033004c40c497d8026430a4bcc013215525d6009919c85f3004c17c42ff80260bfa17dc01305f51b8e00986e28d5f1abc35886b30d5a01f24b2c6cb2369255e10290f28d571924355494d8c8643b248fc6d3123d251e31f9334928b08e49a94869802621a249ec0131eb524e61578f70926b1b6450a43438d9e0d0a496c63123a924a61ba8db4923b1b2c75845df99d2177a48cc37523f52456365930e92271b9c8d649118dce4c32042c61d0109243656a8004920b016420d8221201d240606980f4864b0c9471f81911a910c960bf817d1aad052e3b487d9055e465c2fe834481cf0c9418e80e7265d052602c814b0c320522432c19910c923ee0b78d3091ef147c295893491eb14a41e48f0291e7151441c48ed8c8e0c8a469c119022e1c32466c3150d890bf600982fc918b44940cf47d380461f4a45fc44104a60242053c023014e1d92459c1290b1522b603280630be11a2602c8c090d1217aa450d18722f6117413385a725b5227637386ed16cd0326057929681571b641ae8229015640ec1cb80c890d708a41ac8baa90cb0d648d9832d22e121464288e3f072e38ba428c3a32349201e6d7883909e629b23fdc3890cca08ec14247f584c609a40d681dc8fc301647ac909a8f37016401f90248e8f1b4c292906d23951c1e00c843116f648b422d46758db243aa2d7c6410cc61a3a275c4411d3513463739092896314bc7dc405f8cae19d202ec23b0712463a02dc6571f55) (ReplayFast.packedGroup 6 0x17541e386d0919b184430c869090cb14ac29488e88e77190439d485f85720bea418c90325b5157e309861b0d2115062af8e3117f6389a27dc1c70361068e0d184fa8317150459a8555160905ee0bd818b1061068e0d184b70972364240bc01b01f5203600991b88fd70b0c19047c98caa205a3aec52b20d5033e04b80ce83d708e40f5456999be336c2b58c52818f031c2b443518e320d423acc24f1c1d1d0e36983e88abb15743f5471d8e861c721f5c63b07d519fe11c81c28ad315a42b285671e2d15a672485631c891586034907880f719ec03d455f8abe0e4c1c88e188abf38a41ce8e1c8abb1f2472585691c8d031e2ae85610abe390a03dc67f018e01ea3a2c36313c91d0e2ae85611c951c7672685651e3d1c1e30886190d25177e2ef8afd1c591be60028443087a2f2a37bc51f0a522ada22bc6150c1a115c346469d800a0efc04d83ca8c930e0443246178dce0e0c1578ec31e6917c60978fcc803b275c00e80e316ad170e20d84170d2105ee0bd817702ea35520bdcdd302f634c22d1c41b082e1a520f5c1eb050d127620985a2891b001420083f5199111fe49f83c911b51076376869c87cb06446a343bd85460a9403642a7854e0aa4036427d95660f245ad42758c86123404c918d0d25020e13a80830cda0dec24e40bf817e416413e434788fe116213ac66d0eba0f942f885c3094a020c5898825111e3f443088bf7030600fc26f84dd08fa1d1413a8159172a107454c427581062c4c0c184dd09be0c9413a8123007e19241c4808316260d1c1be841b04b616b41de45f1a606170e600808307ca2c4c7fc841d21dd1316336849d8bd64a247ee850a88ff10b46bf427584f609d42e1441d901a157c2b08e4687cb19b45cd8082875f31646c4434798720df2189c1871a8507be0c781911a65077e3fb83e4832f2e8c1a3817917bd037e290870719bd020e06f80830a42163c2c8866d19be28bc120852b1519060e5c8917e81bf037c09181830106431c97a8be91806158441c418381be048c93540dfa18e060c20d81ef01be23f4041866d25124bd40338129025e17c41898bbb02c63d4c33690150e3e129480f8ba9032e0cb45c28be0830723f404181832512077a0f7c0df11fa020c3368ff110be020c0c18157180e3fc430b8be9097e2b4206fd0c70cda020c06f841b11fa4a2497a885f00ce04a42f886fb03de0c4e0ac8bd883df45ec5e18163098a407c60d40df91fa020c06f928901061174209850b0252058c0efd01f1765037e0ac81828107020c35f858f0d6e19b45db86b10d7a1d741bd81df01ae4a248be8005077e16442f486a101be05640f7841d1585037e944917d000a0efc33680df082e1274285846b024604a407640df8b2219b42c785e90eb2107423f40838cda037c38f84a50eb61bdc44786f91ad24a2430c80e120b22f540a383af0626020a06fd0c70cda1d6c06f86f70cda42fc3ad40df8cda1d6c37b871d176e1d0c5ea875d01ae037c1b987332772058c466914d16f1233637b871d119923f633688fc8e0f2afc80a4095812a1c1a073c6c301cd319669f8db0974704cc5d146d18c661b42576c54515d910ee317843a98bf047c7f442f78dba0bda521c64b1485228632588a08fa702bc3e947bf8daa1efa56ac6fb15a9317674c81891be5316e0be817f1aa931660bc817d1a612efe5df8efa98af39340bc8de0928705cc0be8d3a925f43bc2a2813481770dec05d48f791ee250c292892e988f427c94d84ee988b1ab4834440d881a0fb25eac7310eb92b467868bd51d3d2b1e5638ad08a9b4d34622854d0a922ba2622caf70aa62c9a02fcf9b1f3a017a621c60b0c260a1261dc21121220c7261cc29f053a01b2168cd951b1a0b446bd4c2f8c5618c44dc4c2d985a05cc0bc8daa985b37a40c28db695a32b445654aa3952e14945514c2b8a32146c35c8f8897a72f4c78748f982ae23ea065c0cb0aea23e2614ca6106ae2842324c6491c092e460be81791a651d165c88744984f02b405c8d4a984b352c0c88e9897d7105c2ff4bb5976a26e25edcbeb21f106065f48c0717b6060425f86711e19307e31692cb07d13076211874697b7367c78d84bf1e092f4e2368d5e8c93061c6b045a3882e1172262c45d0c92168c26293b89767300c5d98bdb0ce22f4a60dc34d11892f4e5e98e4697ab19c47824bc99bc6371c3388dda977f19c478043bd97920ef25dec39f1d9d23ee5de8bd48307300c5a9816d177e23ec3388de282e305c46f58db9030638fa0b8c1711bfe05dc6d6417182e2421a603cc071b0d30268a68162980f36943388d9e97d33c6c75786711e452f668a6816e83033abc6c384bf1d3d05be0c0816f1a7a05d46d6416f82de05b46994bbb97763a9a47dcbd91be503f65f480fd11f640f2601cf5f1c493006336875c831736dc0c58d4697ff193422c4b7996f20d1a041c083050e08e45394083850e020c30f80ea97fb183430e845297f70e5c70d40ed8d821afc0764bf9857e0bea5fbc41326e12fb603280610a112fae8ee850297d303f46d54ba5a636007257ed1d30bbe0e6c75e492b974a24aa55ecec115fa3b0423a8abc97cf184486649038c16240a563c5cf0b962b1a388c41307a91c3e32884588d331c3c34c871097c719ac1434a378c223eea51ac66d146e173c51a4ba997520bd25d2cbe31d76))) (q (q (ReplayFast.packedGroup 6 0xc435b86bf010e02ee35086de811f163c2c888e711c617244704087800a0efc5fe8043007e0fbc46a85ed011e01be0218bab07de2354020859111ce238c27a8c72806300141df858f0c1a1644358806f0e7a148459a85e9010e15cc0188bd917aa02ec3c480a081772f5400284b7088605845e640318d6e1afc30689510062034427483231ef9021e03786b1166a183439e90b1010e02ec0628005077e2ff4050843d0df212fc0b08c0a818b16442c785e9000a0efc5fe8cd109e216442c9840d000a10f42c8858f0bd2332423184bd15422a7c54e85bb134d02ee00283bf17fa16442c786b1166a17a4306873d199e3374050843f179e02ec5f78469121a163c2c88b071616172c5844087800a01bc2c8858f0d622cd42f4860d0e7a021c2668005077e2ff4050808f896e1af2043c005077e2ff42c8858f0bd2333c66e8951014210fc0b08bce80df031403785db010e023c2b9860d0c2a1a3c6018417077a1adc3608123063d023e30e860d0b22164c0478bc3011e15cc35b8005077e1afc25f8c1302524bac277846b00b1023e2b9861d0d7e145c04740d5814228ba062c06f0b22163c2f485db0ae6245c47840878bb601bc2b98cde80df176c2c88593081a01bc3808005077e2ff42c78591010e31446258c49087a118c54e8a9b0b922a82050c5910b1e2b1c5648b7d159d021e30e86150d7e145c2c0806f0e0200141df8bfd0bb61adc2c7860d0b2216540508bdf0ea21a44043810d0df210f4062911d18c2166c0a0850109fe13bc10980d515c630c42888b5a828314bc594410d8c1a1854037861d0d7e145c3808005077e2ff40508bdf0d2216043a885db097e043460581290282021c002858f0b221534594852503c709f42e48ab0821b00141df8bfd0e0201bc050860d0c2a187435f851717be1a442c08751005e176c2ad810d0a02050627f83bc821b19b42c78595021a259c0a0911d01010436043861d0d7e145c00283bf0b1e04344b490071561043630e86bf0a2e00141d887b10a9a118c2e483e28143187435f8517000a0efc5fe8cd1199210f42318aa2811f2f7c517406f8e0200141df8bfd0bb6156c01486150c3a1afc2c7860d0b22245c2f4841b0d26248c33687512476118404381fb042e145c0378c4b187a0ff421e87b30072202c3f78775021a078c62483b108c64a542a48a9680df02842ed841b08c2085c0fd80670b22163c2f48917247619b4380855b0f0e0fd435f8923000a1adc28484ef132a12fc58e816100b21be4037808f000a00a4241880b10121dd43bf811725322f02380c5db189e00bc3c785810e02078c0bc8c208e03001466783fd0ab6331c1d884630e0219b43a88481010e202c3f7855725291c06667846319ba00141df8bfd09e2156c2c78591151a257456383c916161c04583495d800a0ec42c784c907c61724584478f8b1e164448b841b190a48ec1d18c948bb70014493895d0ea2176c2be84890d164b243c7861d0d7e145c04380050b1e164425e84b719060e6c1d1854d16522eec292865b04f905d6611817517e51ece21e84828f1f12dc62646bd887a33322edc92712ba1d44043866d000a00a41df861d0d7e313c66a802f07fe04642be802d0d16145c66e878f259232142a68b29198e0e84913839b041a444c01d8ca70ee621fc35e87b31e5e29747da85da97bf163c2c88a8d121a14bc2928ab097b30014266c4b719ad00c62c8858f0bd2337466a86b70d7e139466384cd00612576173892692a300145ef8cd4924f00145ec8cde821f0fbc5d58043007e163c2c8892712a225745be810e9807033420b8a5090cb45347fa447f87de010c01f80050b1e235423f88650bd9300621e8cd297f7001425f8c0497d3329c64a839d19092f860ad8bdf8976303a5ecc4b719b52a0630f858f0c1a099c54089b897ab2f5400243f5800a0fd41fe8cc28f1305841e546bd800a0efc35b86bf0d7a163c358821b05ca1e225eac4b7097e3032491c02f189602e461f48d5800a163c46a83c91245264688d913b1321159e6678567189d0be610e82f882db313c61a816d18412f4e1728266979719048f049258b6a249249fc2f5127e17244a04bab80ae0154230410d975631040868c169757042c08b8c18840308045d543e387ee0f8c84b84808e6b46f439a4ab39c7a2aca190c6ff06412f0e7b583ec977f4e2c34a85751edd2eee37391cf0e191ec61fe87b109052ede944855c9097139c021884a89b71ab435984e889af136c26b49ff97a6118c2348d5a84bb0974764475999e21d6470d41d793fe075a5d9c5031c9527fe2ad8be113fd28f651e84c88feb19443fa4ba3837a18dc12c4b9b8dce0cb41578383105e45ba333c66714b52e5e36491ea8de31bc43758ba68b7304cc2dc4b918912190c22c4b83854219948704b798b9e26e25abd02915152cd632087530e692cbe8df86770112107c85d4b2d85720bf2546ca8d172d2c4e36487088cbb19745d34b058d9e473257ec4cf099a3762568c5cb165d0d2636a8348958719941509332956710bc84740a799f210fc72d4035806a029a4aac6110c321a32105cbbf1d310806100820b1cd50b567168d7705aa384a27bc4f712a92a6659691a0876b0ed490041d98436076250cc4f709e6286247ec77704c623a617583388bcf2e0c11892248bcb179c2f2806c91b7) (ReplayFast.packedGroup 6 0x2282163c3830c9a11cc97c809b06f606dc510847f058e288a23fd1a3232611c48c34473836e262a235c41712b5095631d832f25fa0952230cb970b5d081e21d820688b70d6c3a144578c620a5417bc7bd0ffa0bda227c62f1cf1112e2ee90330422458221fc65515a110f614a843d276226c221ec2950ab2269a20cc6410645081e32b863106b208a40198295215e24b41d286770752081c20281170fa510362ab83ca87ff1d3c87c43f58d921b9c8d743ef87724f021f1c35907610f2e1e5855915290f2e9d88aac876306649dd43338cc21774880432f8c761c9a18fc5570ab226ca189c9fd087628ea17bc92d03660bda181c36721320a5441942f3889e112c086428b8a9e154458f40d585160352174cdd102f238e2145c5510aae2c9205fc28b017e154414542e78c7e179434642bb86ce2662156c6390c662ac213fc36d12f905be1b6816e84fb04e436982af06be1cb43a3887f0c0e1d9a11fc371136105be00982bb02de08fc24f85b884d740bc06e42499e62482207fc4a5091e1bfc8f284e907da040407f42418aae016205fc559017d000e00184d6846b000c33f41c38006070a10bc003101901ee001807a803b000c00e421380064a4a107c0031771039600180e48407000c53f41f5800645620aac00302a9078e00187a883bf000c17441db80063f0a0bac00320e505c6001827e82df000c4bc40eb800603aa0b6c003060501f6001807c8283000c270410f800645da086c0030c4d041e00186c481ff07c453640ed8c7618e44d840e78206212a06fc6651f7d031659480c481ab2dbc2a58b4881a7038c84291e502090346374832f0b9a1c2a062cb4f0a962dd205fc55715bd02ee00180be8143459c52d408f8c3210d453485c0810f0c5c6c2406f82de09e40b840598ab22ba202bc6e710e9015602a818902fe064469a405580aa0c4c6f3405582e605f469c405380064a42021c357173501062ad82348053147c014403f8e3e290a01ec3570c2d00ce1ac82ac80631ae4073402d8d422aba014c6d71671001636b8b36800700a402b8053005a142c01480030c1a1ac406880050e7a05745ea4005805203440168003000a0efc23f88f7079605447ea402d80522eac021803d0006185430e86bf0b1e18342c88033005a15dc2ba80310a2e0434290868d17ea2a34050826b0a4e23fa016c02900de021a014c003000a0efc30e860d0d6200a40168041007e1cf4580815d08b60314069403f800600fc096802924d62afc0168029000a0efc5fe90148083000c01f812d00524bd201fc02d17aa2afc0168029000600141df80fe805b00a4016803f000604b430a860d0a163fa42e1403f92c633741208003025a00141df858f0a16105c5fe8ccf0142243423d8473161100b60018005077e00b41e5815b12a100b60148003005a33744a8815d02b626ac02c925917d100be08f91a0805b335400180050c3e163c306859112a205740ad8ca7179e00b4667843f19be499c64282691b5e09444d6402d883217bc5f440298006001430a860d006600a4017802900662afc00180050c1a1ac401684b717aa2f340ae814f08861cf41248c3306663292016c00302b62f52014c0310ab6000c0028cd507fe00a4001860d0d6225440ae873d05ce337a014c0290cda333c01f8bcf087e02cc24188090efe00b201fc00519aa2f840014033800600141df8bfd0af215d4493402f8aee15d4017868d18020352018c0030aee337a017c5910b1e17a400185770aea106c22b402d89764a646078073029e30d2014c0030af2337a001c005077e163c2c88595006200b402a804100862eac0018c4f158231444a0894f16aa076c85889610a5a1a744714003805a2eac029805500ae00c400283bf0b1e18342c88595005224fc001856b005e1a74971850b1756010c02080050b1e16446318c730b36253a017c003005a1644018858f005224fc294808e800700b401880d10006132c2824029805a2eac01f803d02e9000e5d58043091a00fc0018041006600140148c2118ea331c66e810b04060ec42da81df0ec900b60188005077e00b405d8bfd082e2d1405d8005077e11ac34e802d17fa105c1e5802f0062183435880df219e142c2e2812f02462eb40768b0d02b21cf44c88bfa81bf001486781f501a712fc60840bb805e00c405d80c5818a20e205dc02f005a00c494490cf03ea314405d849519a102ee2b6883880b300141df8a5d150100be627802f005a00c42819289219e132c41c805900da105c2b34059800a07d466e84010052041c094812f0246303c64a8c2101a6083c24b402d806200141df860d0d6200b441c80bb07960164295851f17aa48547ea80df02c21cf206fc58f0b222dc417985c916c1016600283bf01760f2c66a84bb181e4854235805902d902ee018802d107202ec062c529000a163c2c8851f018a2afc0f140c5957e1bda05dc0311072313c2b28cd4805b00b400284cd19b900b60188005077e02ec5fe802d0ad220e205dc031017600b406f40bb806248bc41c40318d6e1afc01880c5017601ba086c043007a1afc35b86a1175600fc6118bf3203a3322037c0050b1e1ac4068810d091201bc29783c9166a254a086c0d11756010c02080050d6e18540878bd90f2a12dc639895e81a30fbc5d58043008200fc2c88cdd18ea331c2f68924818b)) (q (ReplayFast.packedGroup 6 0x19ac1c78301269107de12292f910721b040fb854313ed07de28881a70a86282a02cc059113607dc36042458e9e1bd20fbc66d0bad01661228959048a1b0485986b30d8e1b74850848b133a144402c888f01c2187430c81330a220e1c2e285c70ab22c440fb90d4870f0e1c2ac8aa116f6443202cc2af0b0e016438a86ef0942219c4498fe4848b42cc36e82450ab2282c0db8a58848b091485986c70d661b9c36086570e7e19b41bd862b0b9e175c38e888306821f14817828f10b621dc5c485170a3205445f3471da1661acc36090a106f6193c206888f0c4a1c72122c6c106f6193c97c855104891c761c291a2848b1b34373865704861c7431585cf048a27b41968231123a46548ec4245870606dc577824513f11c7653a81b714411be60db8a768d831b0436f86f909920ddc97c86f500021c7427c855912162424506811916111c7637c86f500021b0436f85510e03156457a46f98d8220e236fc37b1f2e20e2188c2b9002649cc109831105f51b06360837706f60a84332879322c60204118914d050e4be418046d79b5e2a420e9c33503a626a210bc6ff042d1b162ad88068d834ec42ad85d68d7f01ac8b683468b2b195c2ca44c386f22cea08cc6cb0dce0e0c1ab82af065a010c01e930b105e130c08c87e510de06ec1d291c9016a17543d5436186c208a412a452d83320e041d3814b0fcd0f8e1c083e289870abc1c18357098624e2063c503018d011e023852c80db011c036416f808e05ba173c04705cd03fe02380fe8bcb011c2f246bd808e2bfa00ec04700390ef602383bc854f011c15346b7808e30e2358c04726851abe0238bf88d57011c5e246a1808e1eb234ec0470fc11a4e02389048d13011c344467f808e1e9a33ec047110111f6023847c83c7011c0f14677808e2b9a330c04721b908b6023822c8b57011c2d5463d808e213a255c047095518be02389468c4f011c555461f808e246230ec04714e5185e0238a6c846f011c11b42bf808e0afa30ac04714a100fe023803e8c1b011c80d426d808e09b2304c047147d17be0238a308bdb011c51645e7808e287a2edc0471085173602389f28b87011c7b94021808e00822dfc1791a8516ee326850a8b731714332868c8b370a3c8e845958d76215c02d43eb8cbe0faa2c9cd4502fa05e469742ef8ab20bba2c8ce3f02e637fa2c7c3a50ed63cda2b6d13d107115a62b5856d06ae15a450d8555185115a62c78f270ad21cfc33e458f8b1e156c740899106aa18f42c7c56b0a8a1594522456d8ad629842b685431e4d15b62b585690e7e000453086090aaa29ba2b4c5690ad715ac1ad83650e7e27a42b685430cfa3c9a2b6c36506b627ac2aa89e88ad715a42df835b06ca15644f445698ad20d5c2a68559142115a6549855914c1159e11882a110ca02022b2c5bf114915362df8a4483fb07f450045119f0a3e3c51285110c123ef2296d0b72632104404d916d24221aac3fa45218aa20002288c51105ea3e0c00045118a86283a285c6570c620a5411486bb06b200cc42b8b2e8a0b0e141c08a5289eb274c3248a7a89db29e419689ec89c3083c05142078cae0e0c1038faa89bf18e460e44cd828213b224fc66d23ad11a6407915110690c16201811b0ee502f626f8305093e38942668469173a02f4092819e899b361c24f8e2508d2137c5ce80bd060a45f426644df9d5e127c712814f1b0e0c1425c90c71d55135e061917c81b704a493980db1efa3dd426c8216897b0c2447d4469823e0c145ee87a323423a9c2348d4b018634248a783050f46030c684811f23423a9c5ee8d4b0f161dfc26b446988d2352a253c26312062f9c2f3430589ea371c25384bd1d56046c74183050612317225ec30518ba129c27a8dc7062a137c93984bc89bf129c27a8dc71916137c26c810700263df425ecd8702260c247414305894e13d46e383051c4a053c6c381131d060c2495c8c24860b0c14253c4e1094e3aac2ba8ea709ea371c25e84dd1d46118c1fb803b1d5e156c2858df3029e361c01292b9184e3094184831704021414028450b89ea371c2538eab097a137475184cb0aea3a9c757855b030e352c006914d1a1112f627a8dc707f237cc8f88015030e4a7c6a544a789ea371c25e8d8724e612f46c384f1094d1416220850489eb138427a92b9031a352a282c1511a11129e7578eab096e3a7c645849f1c4a04940a785051b8e036c7ba8f7d042e0574253857b18ba1044535830903ab0f5c0ea89a88a0b127c712814f09eb06146f944e19c4a127e24f81791b8d127e0c9849f02e605fc6f98e99061223e475584bd1b0d135e95a8eae899b3aac25ec4b91d5d127e0bf8e99093e048c0be81731a9637cc071910922b613648a68ea3099605f46a581731be601fc0c98d0911f606641a6814d0a2e3abc82d800d1d4d127e0bf83091d310c166458119022e042c0888eab1d06371c6c380db24e60c4418286af09b2041a24bc71d107112562978fb0891b03f41a6937486a70e0453d40a7814e39721a7c35302a60d3a036c41b00da088c868447f852a2ed2239c21705722da2198c5cb0b8e2a22163c8d306620e9a122c2c70dce0e0c239832d06ae0abc367882f048a1f1c3f289d11b7a0e94328809b046247fa239ca2707061b241ad86e707ea288c4c5809b140e197c849863314423d9441c84890542) (q (ReplayFast.packedGroup 6 0x1409e81a901320efc2048f7900521d4c2448fa302be160c74686651e5247dc7d990e08053190c2cb86db087204542928a4512f625fc4f28bb10052076c54941158912000408a8a131e36118c78a41158002122425185970db6045426084f11186066c33286608353001408e80110b2e00044a6413d800a00442cb811d008e44c446e4115902a1f8c81788851e7e045443e89e482770a8411888c8823b1434497411581e64d5c1b2874481e715942a64029837a18dc01487ce80e700043ad401180e60044002864d06e639b40008454802301cc9c08011151e011c4d28343152101ce00891a726ae4e549c09107026603cc4f08073137903ce09985250c660da48698747110e181c21387bd20a603c614a8b1a81bb153c4de40738a4a3bb4415888922d100ae883934702660d543a340118022128c2cb80050e2e00ac03980dd052a264c4f2864d012a03cc14a835713b203c442b81150b8a171c64941158c5641544de40f393260abc2cb85872312278c35686b50b9e1ffc58289c70dd2277c33481f91ae22514688810315a903769c08005002201cc06e933906ae128c2cb85870e2e278c2e78b0501e61ba44ec89df0002459c79480bd081e4bba079c0f10fca2e7a078c51f1a090376002801100e602de1c0930680e7165c36d8439148227842c2896f12d618dc01487cf099100a6055822906ae0abc25185870e2e0a441498073107a19d41e383c30f9a1f1c07887bd09321dec0798ba306960374014813b0f021ebc09e407385260a440558637072e0cac8d980f10fba0f1c95e402b8a4a0cec08e85970db618cc7ab40118b2e1b6c008863324f900460239394800f080c194823b220e19941c48431027e201401040058a9e0014003804725fe148c2519381058241ec0998e7d00e62c82003d2ff2702001402380111526001c4658243119e00aa039c3c90db220a4413882b205e1f8c44490fd098e0b5c7d84011800a001c9c086d90a1a01cc2cc801110fe02dc0238add251a0d7c3964073802200149c0883721fa01cc0238adc80e70abc1af904c80234e0400288c10a1a011c56e8633251a09f2002c00727021b642c387170022128c00288ef11d626c45298637037a0abc1ae822900e604548298d9904b208340788029011a03cc3c082dd126a1ebc3e687c7027640bc3bd85a1078604f63b181bb0ef104561ae82af037a128c36c87bb0f960d4416c870315b503c6114835d055e06f431b84a30db21dd43b287810f3a0374078811504b21eec3db87c506a212641a5813d037616840d483c30ebd06ee2d981e8822b00a404640dd84520d7415781bd0c6e1b6449a89e7027a0232039c5d515b500a61ae8073085613ea002c01109464e0421186350792148c0148115037a0374002883f09e2200c2228471044d045600889a5016f12d49c04029805202ce4ec8535137900a631a81bd00522a141ae85128023004400385c522ce1762008c0072702004445588af005627941b989e30b9e27847cb912a8057148c1e4863508461b641b2872d09be221c442902f10021f8c87e844925a604540dd8073080a02cc8104011a70206f47568996800f001c00893810056294c56d80b715ba149420a9357136102de0238343136100ae315802b15ba01e6292827c8057011c05589b0800f152c38b93810022128c1e98523016e1b64211802b0166220c41b88231cfa20fc409885d022a01cc420876d09e211c43f980791b5e15f415892630efa1dfc1ef8189000e1a8c1678246800f064c201862b0db2161c3bd8705075619bc14b884d0ee2001c11742b1a70200441a18078848f0b3448e40798e2e128c1e98523016e1b64211802b016611ec2018883106e208c73e883f1026217408a83c901e201cc23a87f30b0e13f440d881d0fee1dfc04582470ef60ac403c83e70766246c3af4079910620dc3158078848f220c27e8821106e18ac37980798caa4b141238340802301e400893810db2119c56e85250c6612ec1b28adb0e5a0cb444287bf0fe21a8c8e444bba7022b7429286330a5212ec2ce452983422b6a233c55b15b2190400086df1fb226c40558a5280f3004429c8ac48023128c9c086d90b0e1c5c21183c90a4618d41e98883016e00ac41b883f0806158c41188131cfa217408a807301e2119c4a48011103e152c03c4467a702148c25186d9016e108c015847109e2089e000857a802302cc01187f90f061204045846708c621341d982270021045625185230792217408a84c08a2708a415783c901ba2ddc41e8837072e40fa27dc4a304520abc49a834b0fba1f7c817882b1e7e12fc289448b83da06c2143c67903e63d3c143438f808e273a1c3c4e90d860c821bdc8390e7e4872180d3bd01f909160f684fa83ef08cc6fa404786ee011a0eeca350a21011e9bc8046834f4ecc0b340598a062c9c2798f16808f0dec02c824510721b049b392f90d8e07dc02381dd1b5e0cb418081a70b9e1a6443b88790ffa1db48068a4706ae06641c083a6860319b42498abd060214a4526819906ae38cc8638ee886033b1406b8f1683bb19b42498ba90b6214a40ee8eeb06ae2a220eec62b0cda14a41e488f51dd61f2494d91c106ae199a023c37b25f2016412286c10cda193c04d804727a6218c35f81dd13ae059c4d5816883ef0dec97c80590c9e07dc04a88630462) (ReplayFast.packedGroup 6 0x3a607481de81131bb437789dd13862a9c07480e080bb016c02381a51a164ba428886b3052e01741ab89a1216a022202ec0470ea60a5c0d2805b1a1614441c282c700ba12bc16f42c7852e069402d87530992011c9068385185e0b1c02f86ef05bf270c9818088858f132414cc5c522ce2ed214bd3790ea6016c26481a50c9a142c4ce41a5870a1d4c906805b0992069414b829915960b1c52793070a2215440aa8ab6858f0a6402d833d0aa22ada14cc05b05320cf44ac42998ea6016c26482970876016c4ce4297808e016c124c559137507e62ab89c2834b016c12040898aa2273a02ec4c9052a4d1c4d0405b808e01743a9808900b606949a3899e834b1d4c02e8376804f2454013405d808e0224906805b137206941c2891500ba009a0d2c089241a016c4dc801325d20e149049199112a388421e408986f20dcc0448047034906e62e285cb014106961b9835500b6009c02d86e7070a482444987cb0fe2069419686cf239226042e28f9522ce06cc6de8a5a834b15444c58987034a17142e59167131d069644987f1112a1ff4227898526060b7c4c44027937230bc36585cf004e0e149049199232606e4488889511220a6414b832d205e1f644c1889f0b3e0c143cf883b037e06941a2405da412225c3b688930fe22254424902f0dce1b2c31585cf2332464c0dc82c72392167c14782990806255c02e8e7b131d01de1c1807680b74de402d80898ea60ddc34d405b80b648341b9805b241a18c414a86570dce0e14904805f112a17142e582f704520282018c2b9170a3ca40fc84cd0061016e31886e704920ae404485cf00b6130c42d40898626092431882950cae1b9c38a836f07e2482402f88951122225c3de87fd0fb21db46518471066200cc1ac822908de081c044841f17fe237a1f8c3831a1629321b7c3850876482444a87fd1b022962189c36f049318c414a86570dce47749bc83e706260cb41b186cf23b209241c18330862727c42dd831287cf0a541c2919885ef18c41aa82f6871f0e3c02389c90332010c9d889d2822b29d45af811516a219241f8411596be29d41c083f923ba1d4c5b18b5d022a252c02383e687f329d45af81b721f22d8a1f8c04713710f9e4e68b79139d0bbe1778af90aa22c821c6c5eb1fbe3f341c68fe912550f867198fdf1c35071e211844705d903a636182c301d218f2067c265019e071c0244377a3ba1d5400083e106ee15441f389cd1a162ad40148af487cf47743aa83e1064647741f081550eaa00041bb83e70aae27021f3d1dd0eaa1ccc323861107c2055400082b90e3620641888d6b070642bc7f388971f6a155c4878b3e87c300040db80010ab228320efc6ff03bd0f7e1ba81d307a7347c328809b0c4e0f260fb86b0878b0c9c1aa839f0a810e6e2a08e29072a0e6c73b43c3830a061c69843b38c36182c5e98268842f136410b40838106140a1d5d1c31e9e1a3a198c5c5066202821cbc9bf16590e1e3ad800c85f3426c04d8a368213012433f82f8804b04240124369a0b6076a17dc14f1202086c17d435d843e228a19ac335066e0122144d0d70d4242f2012c037004a1e8211ec61d002e08e440281f30c32223c0188516841f1a2c5c04171847a083c0b8828886a32dbc0028b9886830cb4509432b8322063c69843299a7606346d5431f863e271a174c18d1aa90b7611882690c1e129a16bc9071caa0b5c75b42d396a606145e442cf8aee45f2028c051001907760ee8a3c859b049c9e242b785720bfa158c3cb0aaa2a9213ec27d1d950a4e1f882b684fb12e46cd40e7854e2cca00ac01500361bfc073425986723f3410d8264848f0df44c8800c848b0f241e29126846747044688694844f0d5c29642018dfe0e1a0fdc6ff08e5075636586e0823f1c8c2b541138466091206dc6cd1471030e38c8b04805b179c01640b9956616f2056c12711f901466d182d31d9d00ee34985ef0af500be0c781911a550036017800d1ba237c40c292b91bf500d6006802f044e3742017c2e9001b003471c90a302fe3b7413c84bc801b0034017857b001a00bc7798eef0ac620e2017c02f1dee003477984b91b2e00d477b800d1de632b425b8ee30822427c1174035801a3bcc77b84b91b2e047c6568627090a3df425b822f1dc60ee419a81d4801b3bdc006811f24e6365c25f858b1dc5003601a85751dde156c08f84cb09fe137477383f708c600ec2ed80bd01720034061860d1396088c7398ef90ce216d4240909707cd00ee01a855b0aea3bbc26584dd1dce003401d8edd02a206246fd403b9d721374773803509fe132c77b85751dde156c08f8cad01b6365c089800d00761832006cef7001a344a01dc1fb195a036c6cb802508c612fc771803b017202b474782791aa500ee1fb803b0eca01443fb843907c24f0201ac4d71a2609640b482591b2e091c26e8ee7023e4ae46a9846d03223b74184831718be3ae4100811322aa00d212cccad01b5091e08f810507f237ec00a929f1e5501d603a929e845f49cc10b8f7c844f053c0c28dfa844308742d392d522a5080e6e6818d1a9d07a65e382aa8377114476841a98b8a458209ec65523b104763c8800b0f2d04563678383065a244a014c38304520d64703401186ca47248408f36800b001408e801100520004244864308a61c1c4aa82210ced00a62cb811d0022))))) (q (q (q (ReplayFast.packedGroup 6 0x2dca08cc2af015604620dbc0291fe2010a08ac013004e1132078c0270a7220e2063c0051475016608a80c70a66016401481b701e206f401393b10eb506f601480270e9a117c51440f1a1f203c20dbc2cb008503c602c80290e72010c5144059805206dc5b980f1036e016487c82af008e00a40de802916e5075e36e80291f162dcc02382af005206f63a689cf023304642644059836e0164685851080b3132c07881b7037a011c014802709e6273c5b98511156e140c37b83590e9a0de4264847b052a01647ef8e88837b191c39b8510836f4ec4055802911da28a2078d34b00524ec453d40d780524d2c53c40c78a7a045205bc54107360f141cc83a31d09017607889bc8053009c41c802900ba4c0c063819901ae02dc50c81b6816f00a406380d7016e0cf498181bd0a7e22d450b8a0513d622dc06441bd818e035c0238543130d06de981842f0c9a009c3a685031f462b8439a40d7805201749818047018e02dc05580d7137614ec4e140d78156066419e8363036e297c0de84c908ee035a0dec0ab260610bc326833d008e009c3a686630d8a140c7d18ff10e6a0eac0a98a89037a38420dbc0ab055e046470184c881af196465191650761017601380c700ba02ac06b8a090ab228ca06bc05d0a8a02ac06385431425017601382f500520cf402380b700ba2a444f18977163e25cc06484c900bf08d430e405d804e151417a402981ae00a4701802701560bd42a28a7c8053035c3208047018e009c014874d0d2e20e47f8873b00be140c50c819900ba2eca014c0c7067a00a42a18545142500a6023802881af031c023833d036e4ec401384930eb600a47f881991c8e4acc06b91d70be602f478e916703ba11fc05584c8836f031c01381d701562ea2063c0270832117c19186110a2e129428d86130c3a0af40138d0b0926011c41c80c72566240495c91d702922f8a0c5caed0315032611483590e32196423b8295194618c442c88610fb21ee4237876d215e0d149a28421084a10a41d482b50566483c06440c7804e031a05bc1b706fe187400b8665016d06de0db837f004e4ec430e8455002e07cc11c860b269106de9d88373036e0de41c2838113e906de05581708053009c17a80ab141228cc4f789fb005226320b8c38507022a42095c66d03690466435903107c5045e37d8332822b009c41c40ab804e02ac41c40e981d24d6a06bc02710d902ae9d880aa80b71ba402d40ab8332035c0558545008e0cf41b1853913a5035e05582cb004e0dcc6d780d7218e0cb40958eb481af009c6d782cb065a035a055c0470155035e01380d71c4d02ae0cc832d0a8a009c38d853909ea04544d28daf06c602ac3f483ad074e0a3c14a837f151e19043328171016e187206bc0d71c6902ae4d28363065a1f2c3f880ab1e6a1a641df86a30b8a19d45ab4115865a009c1ab83810c920e9c3f48daf0fe23cd434c86e903f102de11c88048157269416587c50fe23cfc79a8a8b0dca1ba452d80270dba3fc4225875a8087010c9bc8a7914ea02ac53d8027065a045c02386410e9a198c4cc83ab037a395c6d780d71ccd02ae19686e7008e266487891a90113404452d4043811202dc05585c50086459c08a8b6700ee2dca08ac5c51c06459c5be8b668087022405b80ab0b8a1cac0de863706861f3c2e48043051e1634254916716c902de19d811481130e3c013c3ff004d01760ae8032804f02dc013808900ba001455440b78aa2009a01ec8d1006709f41044027a6f200cc39c8047007a078402e8115004e190405b811914f226644f686e70b7246a208cc05d03c2011c0198739004e3e5c1aa8115036e14444e781190156171487441b783c2011c019873900ba045405b81b7027b156450340b79452274c53d88b116e5009e08a8117016e04541c2813d03e20f9c0134119840e2ada01ec047007a00cc39c81e100ba4de408a8119016f28a44e98a7b016e2dba08cc05d03c200cc39c9379022a011c01e8471070a045c09e9193126624c408c8a22822b04545104117822e29e20f8c35114461be4264403d80ba122446881e10cda00cc7cb82490aea0d5439c804706e605740af8be503e209f401e42499f2e0d54019873900ba12240f0866d0afe13c40238373007a235c0f8403d840e00f45b18a2913a6144c53d42078a22273c5af851314f100f601e898b13da00a4503403d8dce00f479a8a75133209ac43b41f195622aec4fc88d91492046455b4103886a189435a85010c2e07c496b8c450206122c010403b8b0215ec3838955025a00ea0f0c1e10066362c0a9885283c3017402380330e721874103806703c219e2103c0330b02187402e80470e7235d444786250c32416c14341f98b8a324a09ec51109922d7c98389ce822f27b453a8a770686011c4cc408980661ce202fd0ad07b64b84119405d80663fc202dc5cb027900ce000805b006626741b9805c8067016c3a984c900ba00cc02f80470491017e1c1873306aa195c11486bb0876142c22b914b0f6e215c47287dd040d00ce1c1805d0e660d543a9805b0992195c0fc805f045200cc2ca86bb0876142c8a580230f6e239456583a9074a414c2e885d3022e02bc3ea405f808e016c2a889cf03f21d4c2648c2f0706017439880890532017a0fcc55100ba1cc4023875300b6132414a89cf034a0a540fc41a581c2) (ReplayFast.packedGroup 6 0x29ec1ad800d06ea274c5b985af110a1fc436480d1051e0ae40a185c5005a2d8c8738b6b0dd21c2438584f1064e0e8c08d928f05fa05840ae8846823707e409f8a7b06b600340a1813b1452004c1e782f1006500b60fc813f14f60d6c0a186d1077e00b42328aba81a307945b5813b14520ae45b98143027e29ec09d8a29002607e436485af0dd20d8444281b30fe20344193907d0e1606a45b140d183f21b242d788850fe2034409f8a7b045218ec1ad88870f7a095c817836103661ba40068143027628a4009893b05fa03e40ae8157038245845b185c9118e41f40ea88db1c9e382c08d87d2838307e42d788850fe2221c36480bd028617140e08f2d16262d8c5ac84f10e5217920f2c1f916e61b240a1813f14f608a40fc863b06b604ec5148013017a0cbc44387bd0f6a2d8c8b381c1a05e04fc53d8229048607e41ad85c50d12220c4228aba828707e409f8a7b06b604ec5148b6f0c5a01cc22d800d110e0dd43fe89d3052a050c5b591670b8a0e2c57d414383f204fc53d813b14522dbc1ad8073001a0dd44e98295087e2dca09dc14313a604ec1b881f906ca0ccc0d0c001001904ee0fc83650daa29ec0f282250bfa180c09d8b6f22d2221c442888b0ffa1fc43b68b73022e0cb44c08b6b0b1a3f842e2837f03422e4c1d3822709e211c40c9858316b104ee3368a7b03ca08ac2fe82af0286274c0fc83650daa24dc49d8b73065a1d04442888b0f961db46de82db036604ec04d8abb04c2163c1d380b5040a044414d87ab0f821e9446d81c084c329ec0f2814313a62dcc0fc83650bfa1d04442832d055e1814159837f1ca63f0491a41e594f607940d9826107022d02130c7db0f9636f45b941e594f6050c4e981f906ca1b541a98b411fce126444587e522d22dbc39381e50c72189455d909b091215b20f2c1f90286274c1b286d50e4e18e455d809b16e6166c1304143867a21fc24c813f096629ea09fd34706e20a345b5836d1452050c0fc89d306aa04fc3e581e4828707e45b183c116e504fe9a3836d14520dc409f81f906ca2dbc4e9829516e610fc1468b6a827f274c0fc863f16e616bc44287f105b218fc0ed910721ce19e40a1813f16d6173437483b7226a472216cc9d303f22dcc2d788850fe20cb41b286d5059606cc10882d90d4647242e2866503b640d482d82b50d190cf67a281f885170a2c57e8ddc85172bf42698f12824b0a2c5b94035806a06747a6403582b64ec409288b322fa15dc2ba815d029e117401a8b950796155c11a836706b626c49888a52824b049419e833fa76202fa19ec8170c390cce152800c85bf0b7c562852f05310c8e0c685be85df106c097804885770d6c15d42c385ca345214bc61d058607348b182ff1252146a08ac11513360d9c14b411586b60452013c02705dd07f601381fc81e7009c0794321804e15a2189c02715d5031601380c4860b009c27b42f7804e2c5a16fc0270eb90b5e013899085a3009c19f42c7804e467a15ac02722610ace0139050854b009c3ab42a3804e2e1a14cc027171d0a5e0138a82850f009c5d8427d804e2c0a13ac027169d09ae0138a92849b009c5a34249804e2c62123c027164108d60138adc845f009c5d7421d804e2792104c0271151081e0138af883f3009c5ba41f1804e2db20f5c02706f9079e0138a4483c3009c51341dd804e2b5a0ebc027135d070e01389d0836b009c4e24175804e268a0acc0270dc502c6058902082570b0c30e409d8e3e070c0ba809c823316440bf81891bd5045e01381b4822b009c77a411385863a2a078c2c30225039e70481871ac9035e16b82d0819f0dd49e940c9891a05ea055d1dd1ff1017e013812a805b001c3328643019e02ac04d8ac31eaa0a8409d908f090e10c4216805f0b56087402481010dfe08c406485ed1a220c840f9802c81931bfc7b792a71fad017e87c805e815743e4064805f8156017c0f340cf854a09d2064d0f9015602cc0aa892e8167009c12340ab8cca4384151867680ef19941de81ea808f07cc3f54043804e03840aa8cfd0ad24c6c25286ff26061c7c023804309ca13a407f929b045e15f40a981a28087009c0d286e3111e1894308861d0036038467e81552606140427f9365008615dc2b9807702d645340558ab9119a169433c40ab854e033a03bc02706fa05640e782a7146d010e01384ff0a02223c30c815519fa15a4021800d01ce0df2023c0272606055467e80e10ad2223c0d2861d036a1b8c006837d02a605640e7857f0b022fac51b4043804e223c98d81a500761b8c2d2810301fd00a6014804319fe093467d404384a6094472840299cb23a141278d0c804f4ec4013883900ee14dc03b8043008e00a40138545139101de0218029008e274c01380b28087009c41c85390085016632f8a06808701640788d0b004e20e40648043005202ac2a28a288087011c0148027164e14445b9804326963fc453c875b00ee045c5b340c99a1600a439f80c90a22010c0eb80d68193380c0558d0b10aa00a451188bb117227b41c080c9140d03c6013883901e2016408a8118837b196c5794115a762045208cc029023215140dbd3b1145104660238029004e02ac1b18043164e2adc36e81b7023229e41b981bd1796132414a847b03320e347438a9907c106f601480ab0ce5046601480ab02321f445b380770e9a)) (q (ReplayFast.packedGroup 6 0xbac6c7880f0f221e0c68680b50122022c3a5843900e237dc6a792dd1daa3d2c20283f71db60ed47694009821600dc1d0800d1a1a327405a8013059602b417582e10012363c106829103fe203c76d8e710f220c3c3c18117020e024434284391e960ee490040ad9a1a00a472c82050159009605483a1001a02dc05880f504c600a40888095004904461f981111daa047e04683348223100c1fb8ed709c63b4a07ac2c3016d00261d082eb1b1e044468680b50012090c05640b183fe0482046c11709221a149448edb080e3b5a01cced5080a0ff476d82211da100261d080090019009605483a1001a02d416580b7016200a41758d8f004a373400480390241002605a82cb05d6363c0128dcd022234340118013114e06ac3ba879d0f221e0407a8009001e023421c811f1dae06ec110929b1db63b4c8c58121861a39c208fc439024232742358f4b07de07d2058c3a11a1a02d41048195015b008c16580b10ee61c4c005879f1b1e06fc1758e58815338c40b58e1d1c7e045c6798251016e02b4054811f0cc63c9208fc031043a155c0da81550aa2070a054d34705ad01be19d82b5050e00c400681710da601bc26480a906ea0254114909914ca0dac48f88870d4e04cc01684ab02aa2c7c7b68adb0cba295a054c06f09920cec0b882b5050e14440598b8315b60494054813302b501be14386d3067605c422d887f09323c24016806f0a224434099811e80df0a1c22d88870f7a0cec0b882b5006200341ba8155012a08a41b5829510f60c0c4968133017a0c9c0c981b300de49cc5964089850e1b4c0189347051a441c1c48371174e054c04a863b065e221c3fe8089022e132414a8655017a3f3c0a14169918a04fe13b831a81130a1c8838147027e04cc003808882b703840d48a911eda2e9c37885890a220abc14386d3006212842fc83488283189459841378be2160a08fc0e1163e15540d4410f8b5e0252025c04b03b503be018800c81a70c4c0aa8026811f3dec5fb80d2803f189400d801f21ee169404740eb8c32189437f84ef09d213fc1dd87d70b6d03961748dd281bb2d242aa8b1a812b037404a93b10a8626f204ac0dd012a4ec401889d900020034072815519fa07aa072c0dd2762271c2aa89bc81bb02542ac85570a8a26dc02189b2812b4ec406e8095005903769d8855101b902966f081851c11028608b90f8812b15644da40938ab22a5a044c2ed15b500c6882803080b70aa48044031806202249d88839026a23cc018c35506b6047c9d88141011200c404a805b0da60c9c04980a501a2028408740a583a6206404d862705862d2a050c531110a1fc43f18887100218e40528fb90dce3ce405040a5814a00b2049c0e506120c1c18580bf262e20640ce828903a61aac27f81d3002a212c27383d30126102420580d10102045c5ca40e59dfe159c08b405b8026016c04d8d1f0eee0f7c34e80f70c4205a407586ff017d029631c86d30946071a04ac0a50112050408f835b06aa03bc072809500b62ef47264095846e194404d8095034d03be0a0835b06aa02f41ce8ecf27a6016a072c35b2762029408f83550062050400980ef00b63bfc13c885f029e0392077c35512ea0a741e940a5823e0d544ba8089028202941aa811f028203bc1ce839f06b6016c08b82a10102217c0ad8e22821f29e42a88a9081df047c1aa897502820d6c08b80ef00b60d54150808110be39fc0ad939881df191404d84890791029611b8651013602540fb81a70af21ac202dc52f01a100c6018835b0da60e441c981412762047c1aa881901de016c05e83850001016e15086b7014a18b40dc805b0d52028420792c081df0e14548403187220e4c1ca837f02824ec408f801306b60d5415280bd05420a7c40c819f18aa38bc01882890bd2393c19880a5870a2a3a044c0890da60e441c9837f0e3e05049d8811f00260d6c1aa803114b6159c1c28171151e18b402d4089a7620d6c0448a910112079408f4089821e05041ad80890a5614bc41c84d501a102269d880890282047c1ad8355014a2a2c85388850fc61fc407740a5a1ae08dc2e280d1014a055453840898d92043c0a0811f06b6022486b82370bba034452d8639096102260878089023e0d6c0aa8a670aa62962044c14106b623cc26a80d108ca04dc044410f86b613e431681fb0d920d6c9d8811f06aa043c392888510fe1f8c3f88f2f241203be0aa80ef14e1043e1ad871f0282047c295852f1072034430f842f021d07ee1ad93b1023e2a440f2c155048105061ad836702824ec41ad83670a8a2692077c2b901dd05063cc899a823f0d6c1b289e90a9e047a072c14101ca079469d81891aa907960c881871bf9050661b818717e103961128319062e0c2415c910703ca03940aa81fb02823ca4497822b0af627fc290820715e6000420e8a5484570794497857901cd08961e1832883cb250c6f481871a8d075629290fa81df11e407783d083534ec40d441c1a3ba30aa0d4c2411699050e08b88511f1a160209dce231b8a05dc74b411f823e27b208dc7fd0f7a0a543038601084e10ac9a28ca31d523eaa068d3b114a6046c06880430819046e524854f148d03465258543148d00b615a814303f204fc53d835b027628a4006837513a60344147866516e6046c347858d0c7e2d8c2e4802c823704ec51481f9027e) (ReplayFast.packedGroup 6 0xa6429c81f8834f03ac0ac416983d6069a066c24301660a5405e83890582441c0a980cd043e06fc19240cd819a05a4842831d04ee0c92105c63907b900966f68024812319b4048404b8096009202dc05b004901ae0358024800f001c012409d813a009206fc0df004900ee01d80248207040c01242098cda0e1a103c36900490816119802483ff1a9401241e98cda07a20fec8c9004901ce336807283f73f2401241f785ce009207fc0ff004902e605c802483eb2efc01241f18cda09720f2c5e500490776418802483b7157c01241d78e0e00920e6cff5004901ee03d8024838f0ef401241c5854e0092065c66d0195070e33685fe837f19b499e41bb964600920dcc8a1004906d63fd802483572264012419f911a00920cac67d0049064e7aa802481030204012418f858e00920c0c8c3004905d6888802482e343a40124167929a00920adc22d0049050e4088024827318bc0124133a1ce0092096c4ad0049049e30b8024824b4b6c0124121a06a009208fcff7004904762ee8024822f178c01241158bc20092088c6870049042e342802482131a0c01241078d02009207ac6650049039e322802481bb190c01240db8c7e009206ac66d0935033633685ea817f0a8401240b78d16009205ac489004902c633685e8815f124401240ad891e0092054c69100490296346802481431a540124091822e1d22046c031183d022e018904080fb00c47db4077831e0c8a035c06b00ed01e60a982fa80e300c43c6406d819a083a033c0310e81017611182ee809f0b041a740458176138201cc031066500960128545007200c402282d100190116012854505a200e4012852b0ab601140a980a517ba039a022c025033200e42958e4c804b0dec0128039008a00c4027805d02aa4c0c5208ad9092a21fc24c8cfd151e0e046f7910c80bb013c02291aa809f20e42a880430e01013609c807906be0abc2fe85fb069620b48e54045815620e201cc03903e2153c1244039808a00e42a2804305450116050822e807309342aa8248801f003c71881911a81008e37386ef0351003e0bf896c8017155413a4009a18e067401c93b1001604b4004861509fe00d47e682b7039a008a004c009218e00e4005812d001e4944026400fa18e15d4005812d033a0a240048039276215dc56190ff008a00d4026806b08260a5c15b800f061a0354105818f1791003e0078282809b067435589cb10e61dda022d0c7033a13fc19a4009809e002c01c90c7008a4ec402693d304620c2c18483070aee00342ba812d00120c8405f84ff188e09645ca860b0799013e0058039218e4ec4026819d066a0a5c27f80be809b431c9d88307033a002c30a84ff24a24c5c0114045a68e00e6005812d00720dd47e64039801604b4026800b06ea002c118800b0436431c9d88045042a057c0ae857505f2013c031806b00720d542f686290c963614142837f00ba006494f405d8aee15d41ea8b950d2a060406d8ad903ba3edc567404f80c601ac027800a80730114005803900d6018c10a86fd0b82013e305861b02be17b2026c3750671011600590c70aee15d420d869304464a8c13682ef05ca28dc1d991570e1e22b42f986fd0c96099c31193ae8073431c00586ab06ea4942012c69f01b9002e8638577004a086c096833905ca002c0ce806d27621aac20984ff0aea00e40228151009e013467083110149013e6b98c15030a0c446b6404d897e33047008311030a2e32022c0bd0b46104c24e8b950796155c2aa805c8073086c355819d00260aac33b85a925ce2e5401bc3cb0aae0ac2014c313048d00968638577004a13fc0ce833500520e240594025a7620092014c0b3058208ec1a740258cf2008e30e80be801f310c5eb887304d24b8c00b929e801307f41ab80d080074d1c00180b7001e0cdc0338009004a003408b802304861d645bf82111f91009605b800f066e0b7416b400f8012000c05b92bb004a0e4c01480030726003c05e402999de090c12982d705863832012d2bb001202dc6788e1b004a093c707821b05860ce2012c00300470034007c117010202541c081748017086c474400982fe000e00180b702ce0b340b54003815202dc0018cff015e02f4004800b022e1a14749800f00463a542b788388047088c94482ee801f19b467f855b1d2e110424188090efe024416180288017000c0548e85017a00c467f80b700163a4c08b88310abe23347bb800f17223a5c16184410052075a007c1990229002e0018e85017a00c408b800b1d2a008c247800f006d008e0018e85017a045c0058e95006202dc0118025006f0c1441c402589220b0c3cd8263005236fc26781b48047045c00784910669003e08b867b21820a92005c0b7025e11aa004c003015202f467f80af016e0b0c0268cff059600a472880091b061e14005800f221d0026728804f07e631f47428013059603dc00487810f4a07145c58597078e39a47488a2b061e01f2004ce51009a011402783f30046024421c82451d220f6c74b88bf022e3a4c342916080070b2c05480b7074202d4686800d004a373400480370052396400182e31b1e11a408e880e8007327400982ff0072023476a83fd08060fdc7688ed71da6000c459403985fe049c1f9801302123b6c08b83fb0802458476984091da100de1f980370486047c01c40378596))) (q (q (ReplayFast.packedGroup 6 0x1240ce80150572017c01f803880bf07840ae81e880930a640208477048d010600a807300c20a640cc8063008209ac1c0804d0092391c71f8c55242609c413d8e4f22ce0bcc86f82f6809b01cc05e8295019e0872024c0351fd20dd440c4041a676005201fc6ff0086004c9ab806b07be021407b82c4802b4ec40248041002a00fc531404180820054865802080830054123803f8a9e0086005802c802b0124079826f041202cc00a8063053200848fc81be80430664137815702a635e472684bf0972147c7208e4b005a104c94480d5216d005602480f3002a00ac36983e910fe12640108a33150a01341c0910d236e00b2010c0490da609bc059802b026a42dc98c8411004228ac85040218136194485b803f08e2186c329808d051e099c0e7861c802b18b4024826f016603cc104852f0e5e2224283805f005a20e4041819908f615c4020812b094a077c4478015104a056421988bd0041017e316872f10fe341429c8a8480934d5c0248031012a017c03c407d831225c2024c09100e64d5c10e804900f30334006406d8462489406c406b86ea20640e9869c80cb09d429d824680c700ac031847b0ab64ec413792a905be3c6a031d3b1053201860258043004d012e9d8803980160312015c02b00964ec411a402b807203449ce804b0072034401880610056018c0258001007203449d8803100960034066823e80574ec40258abb00c22b6c03293b1009600e4068935701da00aa032c03901a200c4025806386da0682015c03901a24ec40258a0300562b341e0828d15a500ae07a803901a208ec39080db021a107c0154061a762012c88c8ac480734ec40258adb0072280c1968227158a01841e5804321962aea030d3b100962b6c01c8a03065a0cec282814b1dc900e69d8804b006201844d88375034200e2030d3b100962b6c364803104520cbc43f84991fb62aec0aa83cb00164ec4025853f1589012e025800b0aa2024a025c5451e81012601881e706c60872023c107017500f67168ebd02ee372201bc0dd08b100d6959849e805f03d405f8087023d007e1aa8ba10641003e3758b132102019a005c71f001e18740ce819b2636005c00d800b009600dc0178155094a1bfc0f1888f01c20c8407d804902b218440a9801f03ca023c2d681cb0d5613fc0d1402f8016003c30e8017253e066c0178035007a15ea01ad31b006e00bc025800b001e187400b9205001200d401d851b02a61abc0c8402f805e00de005800f03fe05448fc402f801e15e42bb861d0036002c00b929f263600bc0ad8679029206b40e486ab253a00940888292805f003c30e801b23e2012c0318017253e4c6c0cd8321005e054c0f585190d72011c0788338805f00bc1bf929d006e0002025c00b028e146c308804a807b01ac093400b80c6017c01e8cfd1d9a1d845d0800b019a025201ec00f00be187400b929f2636067438f803d01960024030867903e601940aa9331039207440eb8035253a1f0c05886af02a60b4a030c00f0012017c30e8017253e006c0cd806123e23dd4095831d09fe07b4355403d801e017c30e8017253e19e40f980652662072401e849f029e07da032c3210166003412d815303ed00f630e800f0cf2017c2bd819b039200f2031c00f0336187470b80ab23ba07045ed817d0af6053c0068321057a240403c803d83a2189c01e4037806e002c12085570ab218e4364807d15c901860f78d57031a3752007c00f00be0192024c1a5111e187425281a6801f0194030888f0c4a069498d8cfd0c3a4c0c37f84a502aa056407581011efa01b42be84ff00c601247c3800f039e071404b81fc801f0c8431281eb02d62ae4007914d01d230ea031c06301e200a2036c57301fd019603081a52636223c30e85810afe14040ac80650206072c0ca406580c215fc447861d034a4c0c0ac84a501d6160420b905b03860c9418b814080c3187400b806d00c202740518065018214242be409d8c3a19e404e806d0c3a06bc0a48197028e0ebc030931b064231940ab81eb17a222f4078825b02821a741ec81f0813b01b40cb807700c2187411c80170e3e004c07c81050cf205b416185151aea2fb402f809c820b01b40c1806d263603e41d7861d002e19e40f993310226074435c90a10a2e1c440a08593214a05e4221840d000103e630e806d00c215f42bf86790392017c09340618c3a005c0348061014603e40828203066a04c2101d31b0c3a005c15f806101462f441d78069025e0bf40e883d703e312fc2c941058c3a005c03080a3032e051c0c182390642017c0f98c65004a02fc0f540f9832e051c0ab80f9040501b630e80170036041403080a326b615fc2be823d062e08e433c806d03e107de0a0851a83e3187411c801b047a005c082806101464d6c2bf92730afa0c5c18a816b03ee07c405b41f783ee15fa036c06d03ef017c012417da3ba07040a9857e82cf4ec41524117816a07dc0b34115822e0454024417999ce05e40be8ce4805307ac50a400b80520c4c00541d78246004c10b8319042505fe82d81d680ef05fc03b8d2d02fa36ca0f0c35d093d03be02f80ee836315440f0400f886618940b58165229a1824632800f062e0c540d84203864231920c8c3210019039619580e4805f00bc10140e9862e0092071c0e30d6603a424b417f80ee05fc0c88d26837f) (ReplayFast.packedGroup 6 0xc2400281db03f5006e62d83e50041006600482cb1efa005400c80170012006c012819f25ba441a012c0150066001416581eb005e064c96e914d0af2058a00dc0150012006c017914d0101006e00a8033268e006405780b5059628542bc80b28033005c00c8015000a076c16580df03f6084406b81eb0052177a00cc015000a005c0ed800901d2005418b801b00ea06d400c401b803645340b5401b80320d346044019802a001416581eb0502049200bc2cb004a014400b802903d5005e0198009004a0064028819b059600d406b821925e6005c00d800b268e3dd40a682d7187637e413c81871aa100d604f800880532cac9a34025804a00cc00a857d016e15fa012c033002a0024091802509fe071a012c0090246442493982cb04be059488381ea80330b2c7314009802a00cc00c8009006a0b2c7e6819b02f60c1c028812100a5006600a8019000a037c004803500320b2c01281eb05ae00cc13c8ed91b9e05dc71b819b1f99009600a803304e609e41658721009e011c09b40198066005401a8009043e0b2c05780ad0212006496e8207017e07ac01e4019802a00cc0048035015a176c05786bd016a0b2c07e817b00a228541a68028801300cc00a8035003202b4004800500160ebc0728579060e0c2c0fa833e8033005401a8009000a076c00a80250399002601a82cb224a407c00a800500820b2c01a9251224a453405180f522ce037c8838019002e020c05481eb05ae07641f6802b01b60c041ea8009051613ac0538d0f09ce093c0424041a5ba010c00a9107000a0b2c0c980b2807b00cc2e186ab02c900d600a8035000a0b2c01e804101424b740c9805e8083010401a403d806a010c020803c808700cc2bc92dd185900f601e8015000a0b2c06f910703d60b5c6e781851bf100f60198015006a001403f929f229a002c06f8015006a01fc1658169268e06d41c48157042200f409d83a305a9010613c813e806b00d402182cb00a20104029c1eb05ae4dd2020c0fd0192051c02040358066005402182cb044a002c01a814f01ae014410892f30242275a028c015017d010e0198015000a0ebc0ce82cb001600d41128151029e035c0288579059e077419f82110401007e165801f008300c4013403b8066005405a872126ae01ea008c05309a1001601982cb000a0044044806e802300cc002807100862562002c071000a00cc0218026800b00cc00a832d0b8a0b2c01880050dce276c02b887110de00ac3b48f2f016a043c033909b013617d430c8f99017e0dfc0dc806c800b00cc00a807100860b2c0168011007604742a7800480771ba42a7806a802300cc00a8071008600b401885c5002247240158871016a1da408780672226412c9ab909b013617dc287803b0186044402040718066002c19f40418372010202fd1070165016e01b804d8aa204f201bc04d00fa154400a802d006e0e1402f82b91032016c0e98139024e2d7c038809316cd016e01b933b00b900de364805b012a017c9a382bb006d016e00a805f10321b2401680e7025a074c05f8175046200ac156812704ca016c06f81b3022a10dc0458b5a80bf01f42a88375012a0db41aa805d0d9200de1978887205e00b401b805f00cb005436486e70c7639940998052806f00b401b805f8ab2295201bc6c90dce18ec73283eb00a62bc48b39329006d01760168a79139e0fac57b40578d92015c79b404d811a00e201bc0150b8a119401585970216013401b845d085a4a82026c01502ce0ae40858099127a013402e857c80a7197c0de404d935205845964039809a00e4032804d809a010c019404d809a153c029404b802a05c201cc04b1071007603b801d00a9001602f80050071021e04381b680df01bc030409381be08c402d81148123002c0194065a7620192047d3b1068102369d880d281134ec4044406fa76201ba016d3b10059021e9d880c6804f4ec40134085a7620c7a002d3b10009020e9d8818e80fb4ec415a4079a7622d0a039d3b1143901ae9d88b1480c74ec45314061a7622a4202fd3b115f5014e9d88246809b4ec40fc4049a762284a020d3b1151500fe9d88b3c80734ec45874025860e0092019c039007e00cc07093b1031500ce9d882a5002a051c0a28153029e05445d283330c3a0c8415e89010d5e431c0e88faf006602e4102403fa76200e438f82a5002a00fc19281830082051c071802f00a6004c0594041a7620a9401f8183007220e48fc80410ac2048c2ae4041a76200e4152803f03060c9400a80410a3a0c641c4847d005e02ca020c71f0d661ae42528212807f4ec401c82a5002a010413c817f007e1474252818a807f00fc41c40419072046401fd01f25ba2eda01cd3b1125d00d61d781530449008662d82c8802b00d4010801500621514005838507ea0bd201ac021002a1544018838507ea1fb2010c015004215642a28035008609f201ac73f004d00861898015a76200e400a8031004208241ba809506da3e94445876d04de0a5405e8035107213141f186d72301008601c801500420dd40774021807200c431680210e5e21fc4118887007e10e404a855b0da6002c016811b239606240b98302804300e42928020807f00e404a82950056002c01c80310c5a00b429784230e5e222c3a3876d00f900e60398049008211c42c0801500720134031403980c6)) (q (ReplayFast.packedGroup 4 0x6ec03c401d802a00cc01b8123033605c400e802a802f000c0198031000a140427885110da6005c01680730dd6075444287f10e1a151c0474017800600cc002851109e21b9c00b802b003e025402d84610b8a012a00fc033002a005c01580b501ba01a404d8347017e06e200bc0170066066c0028123003b14bc2c08007806615cc62b40058066000c002800b009a00cc0018015000a14440038031033600740c0802b1e6e221c400800b0b0611c401680490a8e4b4c03983bf0dfe04040438ff309b606ea00ec0330016006e00080178006016c01940118006154450340078066000c0028039001606c2002c033033600cc04880370afd000e00f80150066001c0018005016a037a001c0330016009c00b8002801318e426840078066002c00a80090006009c16581eb0022149c003802a8023025431d802d0daa001400c9167070a004200cc7ed005900269a38009004e14940014009804e02540018009002f14bc0154009802a00cc016800522ce227407a8f4511161db444287f1059602d4041828f001213b453c8f3526260eb2004cf4510fe12644ea40038066005400b8009000a0064184830d004202bc01286130c46186c0d580450af2002c02a801d003600ec0014025802a002400c830d0612005c0fd4021802a005c00c8009061a) (q (ReplayFast.packedGroup 3 0xc01880370a221b4c00083850012154402c4005800a006c0194005802a00cc05a8027006200140068007033a057c8bd8116800f00cc00a8142800b00140488026800b00cc0058033002a00c40028129025e048c28084f10336005c15c88190ede00dc1ba81b3012a003c01180130d92043c230887f0b8a3cbc0b8802b0a5e001c050828f04aa03d430180a51f32036c1bf8396802700cc007801710320dd40028129025e09fc28081a90a920172007c0171032001409782b9025209fc016800f21960182007c033002a0dd404a863b025e1dbc00981290a0213c408788850fe200742e2822110d22c4c007803f0dd2) (ReplayFast.packedGroup 2 0xcc005802700620014015852f0c7200040018007070a1544006872f06da0dd44438885012a40bc3f180190ab22954125892102e62a1c4b2806515e1001e001833f004e001401586ff0a5e00b401886d3041621fc682816f0a9e018a001c003000e00b42a78048800f156400840018066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31256 : (runProg 6 (evenMask 217) (s31256,get4 s31256 0) p31256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h64 h78 h87 h91 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31256 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),Z5361,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z6122,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R Z7376 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3874,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1175 87),Z5568,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2055,Z6470,Z2055,Z2055⟩,⟨Z2900,Z7641,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z529 91),(R Z4526 u103 103),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1340,(R (R Z5735 u103 103) u124 124),Z1340,Z1340⟩,⟨Z2275,Z6821,Z2275,Z2275⟩,⟨Z3060,(R Z7796 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u15 Z716 15),Z4732,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5844 u124 124),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R Z2504 u110 110) u111 111),Z7108,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3730,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z5391,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),(R Z6218 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),Z7429,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u87 Z310 87),Z4128,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u87 Z1212 87),(R (R Z5660 u103 103) u124 124),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6546,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2921 57),Z7668,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4596,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1391 91),(R Z5752 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2350,(R Z6897 u110 110),Z2350,Z2350⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7848 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5112 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1620 32),Z5864,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2585,(R Z7166 u64 64),Z2585,Z2585⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3783,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),Z5414,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,Z6306,Z1939,Z1939⟩,⟨(R u117 Z2781 117),(R Z7467 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4311,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5690 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u42 Z2157 42),(R Z6628 u64 64),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2943 121),Z7707,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4656,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1459,(R Z5808 u124 124),Z1459,Z1459⟩,⟨(R u47 Z2409 47),Z6936,(R u47 Z2409 47),(R u47 Z2409 47)⟩,(R Z3233 u64 64)⟩,⟨⟨Z887,Z5161,Z887,Z887⟩,⟨(R u42 Z1717 42),Z5986,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2661,Z7230,Z2661,Z2661⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3832,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1119,(R Z5540 u103 103),Z1119,Z1119⟩,⟨Z1981,Z6378,Z1981,Z1981⟩,⟨(R u117 Z2833 117),(R Z7530 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4492,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1316,(R Z5718 u103 103),Z1316,Z1316⟩,⟨Z2230,(R (R Z6700 u64 64) u110 110),Z2230,Z2230⟩,⟨(R u121 Z2981 121),(R Z7744 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4704,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1509,Z5826,Z1509,Z1509⟩,⟨(R u47 Z2458 47),(R Z7026 u64 64),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3319⟩,⟨⟨Z916,Z5189,Z916,Z916⟩,⟨Z1787,Z6058,Z1787,Z1787⟩,⟨Z2698,(R (R Z7289 u64 64) u110 110),Z2698,Z2698⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z5366 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z6142,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R (R Z7394 u64 64) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z228,Z3878,Z228,Z228⟩,⟨(R u87 Z1179 87),(R Z5574 u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2070,(R Z6490 u64 64),Z2070,Z2070⟩,⟨Z2904,Z7647,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z548 4),(R Z4537 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1373 91),(R Z5739 u103 103),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6828 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3073 u64 64),(R Z7813 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z5079,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u91 (R u87 Z1590 87) 91),Z5849,(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7120,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),Z5396,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1887 53),Z6238,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2753,Z7435,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),Z4183,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1224,Z5674,Z1224,Z1224⟩,⟨(R u121 Z2125 121),Z6562,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),(R Z7678 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4618,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1405 32),Z5794,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u42 Z2359 42),Z6906,(R u42 Z2359 42),(R u42 Z2359 42)⟩,(R Z3181 u64 64)⟩,⟨⟨Z833,Z5131,Z833,Z833⟩,⟨(R (R u32 Z1630 32) u64 64),Z5868,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2607,Z7176,Z2607,Z2607⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1081,Z5524,Z1081,Z1081⟩,⟨Z1949,Z6322,Z1949,Z1949⟩,⟨(R u117 Z2785 117),(R Z7479 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4396,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),Z5694,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2162 42),Z6646,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u57 Z2947 57),(R Z7723 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z644,Z4671,Z644,Z644⟩,⟨Z1471,Z5813,Z1471,Z1471⟩,⟨(R u47 Z2413 47),(R Z6945 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,(R Z3261 u111 111)⟩,⟨⟨Z892,Z5165,Z892,Z892⟩,⟨(R u42 Z1729 42),Z6002,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2668,(R Z7244 u110 110),Z2668,Z2668⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3841,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,Z5554,Z1126,Z1126⟩,⟨(R u47 Z1986 47),(R Z6398 u64 64),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7569,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4508,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1327,(R (R Z5722 u103 103) u124 124),Z1327,Z1327⟩,⟨(R Z2238 u111 111),Z6736,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3001 57),Z7754,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4708,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1518,Z5830,Z1518,Z1518⟩,⟨Z2465,Z7038,Z2465,Z2465⟩,Z3331⟩,⟨⟨(R (R Z942 u23 23) u27 27),(R Z5329 u103 103),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨Z1805,Z6074,Z1805,Z1805⟩,⟨(R Z2713 u124 124),(R Z7303 u110 110),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z5371 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z6162,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),Z7406,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3882,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1193 32),(R Z5585 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2076,Z6510,Z2076,Z2076⟩,⟨Z2908,Z7652,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z557 4),(R Z4545 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1377 91),(R (R Z5744 u103 103) u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u47 Z2299 47),Z6846,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R Z3078 u64 64),(R Z7822 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z5086,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u32 Z1607 32),(R Z5854 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7129,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5401,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1907 117),Z6270,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),Z7444,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4188,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1244 57),Z5681,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2140 42),Z6578,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2932 121),Z7688,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z595,Z4633,Z595,Z595⟩,⟨(R u32 Z1413 32),Z5798,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2372 u14 14),(R Z6913 u110 110),(R Z2372 u14 14),(R Z2372 u14 14)⟩,Z3197⟩,⟨⟨Z859,Z5137,Z859,Z859⟩,⟨(R u1 Z1663 1),(R Z5872 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z7192,Z2613,Z2613⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3805,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1090,Z5530,Z1090,Z1090⟩,⟨Z1963,Z6342,Z1963,Z1963⟩,⟨(R u117 Z2789 117),Z7503,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z387,Z4420,Z387,Z387⟩,⟨Z1299,(R Z5699 u124 124),Z1299,Z1299⟩,⟨Z2198,Z6666,Z2198,Z2198⟩,⟨(R u57 Z2951 57),Z7733,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4680,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1498,Z5817,Z1498,Z1498⟩,⟨(R u47 (R u15 Z2417 15) 47),(R Z6997 u110 110),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3298⟩,⟨⟨Z899,Z5170,Z899,Z899⟩,⟨Z1750,Z6022,Z1750,Z1750⟩,⟨Z2678,(R Z7256 u64 64),Z2678,Z2678⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3859,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1157 87),Z5558,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,⟨Z2878,Z7588,Z2878,Z2878⟩⟩,⟨⟨(R u42 Z450 42),Z4512,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1331,(R Z5726 u103 103),Z1331,Z1331⟩,⟨Z2242,Z6783,Z2242,Z2242⟩,⟨(R u57 Z3013 57),(R Z7759 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4720,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u78 Z1534 78),(R Z5835 u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2480 u64 64),Z7056,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3351⟩,⟨⟨(R u91 Z952 91),Z5334,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1817 u103 103),(R Z6088 u110 110),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2717 u124 124),Z7338,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z5387 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z6190,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),Z7423,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z3931 u103 103),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 Z1202 32),(R Z5656 u103 103),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2080 u103 103),Z6526,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2914 57),(R Z7659 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4550 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1386 91),(R Z5748 u103 103),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6873 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7836 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5107,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1612 32),Z5859,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2573,(R Z7144 u64 64),Z2573,Z2573⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3776,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5405 u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1924,Z6286,Z1924,Z1924⟩,⟨(R u53 Z2761 53),(R Z7452 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4281,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5685,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u42 Z2149 42),Z6610,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2937 121),(R Z7696 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4646,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5803,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6923,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,(R Z3207 u110 110)⟩,⟨⟨Z877,(R Z5142 u103 103),Z877,Z877⟩,⟨(R u65 Z1694 65),Z5970,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z7201 u64 64),Z2635,Z2635⟩,Z3528⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3827,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1101,(R Z5536 u103 103),Z1101,Z1101⟩,⟨(R Z1974 u110 110),Z6358,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2809 53),Z7522,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z404 1),Z4483,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1310,Z5704,Z1310,Z1310⟩,⟨Z2219,(R Z6685 u64 64),Z2219,Z2219⟩,⟨(R u57 Z2955 57),(R Z7737 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4691,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1502 32),Z5822,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z7015 u64 64),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,(R Z3314 u96 96)⟩,⟨⟨Z911,Z5177,Z911,Z911⟩,⟨(R Z1763 u106 106),Z6042,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2684,(R Z7274 u110 110),Z2684,Z2684⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3864,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1163 87),(R Z5563 u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2042,Z6450,Z2042,Z2042⟩,⟨(R Z2885 u64 64),Z7634,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4521 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1336,(R Z5730 u103 103),Z1336,Z1336⟩,⟨(R u42 Z2256 42),Z6796,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7768 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4728 u124 124),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u78 Z1545 78),Z5839,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2500,(R Z7081 u64 64),Z2500,Z2500⟩,Z3357⟩,⟨⟨(R u91 (R u87 Z961 87) 91),Z5355,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨(R u4 Z1827 4),Z6106,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2723 53),(R Z7358 u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),Z5362,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z6126,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R Z7379 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3875,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1176 87),Z5570,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2056,Z6474,Z2056,Z2056⟩,⟨Z2901,(R Z7642 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u91 Z535 91),(R Z4528 u103 103),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1368 91),(R Z5736 u103 103),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6823,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3061,(R Z7804 u110 110),Z3061,Z3061⟩⟩,⟨⟨(R u15 Z717 15),Z5074,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1557 32),Z5845,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2506 u110 110),Z7109,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),Z5393,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),Z6226,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),(R Z7430 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4133,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u87 Z1215 87),(R Z5661 u103 103),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6549,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2922 57),(R Z7672 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4600,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1392 91),Z5789,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u42 Z2353 42),(R Z6900 u64 64),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3158,(R (R Z7851 u64 64) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z817 1),Z5113,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1623 32),Z5865,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2600,(R (R Z7169 u64 64) u110 110),Z2600,Z2600⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3784,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R Z5416 u124 124),Z1076,Z1076⟩,⟨Z1942,Z6310,Z1942,Z1942⟩,⟨(R u117 Z2782 117),Z7474,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4312,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5691,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u42 Z2159 42),Z6630,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2944 121),(R Z7708 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4668,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1464,Z5810,Z1464,Z1464⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6937,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,Z3246⟩,⟨⟨Z888,(R Z5162 u124 124),Z888,Z888⟩,⟨(R u42 Z1720 42),Z5990,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2665,Z7233,Z2665,Z2665⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3833,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,(R Z5541 u103 103),Z1123,Z1123⟩,⟨(R u47 Z1982 47),Z6382,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2834 117),(R Z7535 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4496,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,(R Z5719 u103 103),Z1317,Z1317⟩,⟨Z2235,(R Z6710 u64 64),Z2235,Z2235⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7747 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4705,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1511 32),Z5827,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u47 Z2459 47),(R Z7030 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3321⟩,⟨⟨Z917,(R Z5191 u124 124),Z917,Z917⟩,⟨Z1788,Z6062,Z1788,Z1788⟩,⟨Z2699,(R Z7292 u64 64),Z2699,Z2699⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z5367 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z6146,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),(R Z7397 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3879,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1180 87),Z5576,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2071,(R Z6492 u64 64),Z2071,Z2071⟩,⟨Z2905,(R Z7648 u110 110),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z551 4),(R Z4539 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1374 91),(R (R Z5740 u103 103) u124 124),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6835 u110 110),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3074 u64 64),(R (R Z7814 u64 64) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z5080,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u91 Z1592 91),(R Z5850 u124 124),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7123,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),Z5397,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1891 53),Z6246,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2754 53),Z7438,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4185,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1234 u96 96),Z5675,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2126 121),(R Z6566 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),(R Z7681 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4619,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1406 32),Z5795,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u42 Z2360 42),Z6907,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z840 65),Z5132,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5869 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2608,(R Z7184 u110 110),Z2608,Z2608⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3799,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1082,Z5525,Z1082,Z1082⟩,⟨Z1951,Z6326,Z1951,Z1951⟩,⟨(R u117 Z2786 117),(R Z7482 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4417,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,(R Z5695 u124 124),Z1288,Z1288⟩,⟨Z2189,(R Z6650 u64 64),Z2189,Z2189⟩,⟨(R u57 Z2948 57),(R Z7726 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z645,Z4672,Z645,Z645⟩,⟨Z1472,(R Z5814 u124 124),Z1472,Z1472⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z6981 u64 64),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,(R Z3263 u111 111)⟩,⟨⟨Z894,Z5166,Z894,Z894⟩,⟨Z1735,Z6006,Z1735,Z1735⟩,⟨Z2671,(R Z7247 u64 64),Z2671,Z2671⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3854,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,Z5555,Z1127,Z1127⟩,⟨Z1987,Z6410,Z1987,Z1987⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7577 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4509,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,(R Z5723 u103 103),Z1328,Z1328⟩,⟨Z2239,Z6740,Z2239,Z2239⟩,⟨(R u57 Z3002 57),(R Z7755 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4717,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1531,Z5831,Z1531,Z1531⟩,⟨Z2467,Z7041,Z2467,Z2467⟩,Z3337⟩,⟨⟨(R u87 Z944 87),Z5331,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R Z1813 u103 103),Z6078,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2714 u124 124),(R Z7306 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z5372 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R Z6166 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R Z7407 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3883,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u32 Z1196 32),Z5586,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2077 u103 103),(R Z6517 u110 110),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2909,Z7654,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z560 4),(R Z4546 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1378 91),(R Z5745 u103 103),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2320,(R Z6847 u64 64),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7823 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z758,Z5087,Z758,Z758⟩,⟨(R u32 Z1608 32),Z5855,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7132,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3418⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R u117 Z1056 117),Z5402,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z6274,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),Z7447,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4270 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1253 57),Z5682,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u42 Z2143 42),(R Z6598 u64 64),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u121 Z2933 121),Z7691,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z599,Z4635,Z599,Z599⟩,⟨(R Z1418 u27 27),Z5800,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2402 47),(R Z6916 u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3199⟩,⟨⟨Z864,(R Z5139 u103 103),Z864,Z864⟩,⟨Z1680,Z5954,Z1680,Z1680⟩,⟨Z2622,Z7193,Z2622,Z2622⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,Z5531,Z1093,Z1093⟩,⟨(R Z1971 u110 110),(R Z6346 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2806,(R Z7508 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),(R Z4470 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,Z5701,Z1300,Z1300⟩,⟨(R u47 Z2207 47),(R Z6670 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7734,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4688,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1499,Z5818,Z1499,Z1499⟩,⟨(R u47 Z2418 47),(R Z7000 u64 64),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3304⟩,⟨⟨Z901,Z5171,Z901,Z901⟩,⟨(R Z1760 u106 106),Z6030,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2679,(R Z7261 u110 110),Z2679,Z2679⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3860,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1158 87),Z5559,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2032,Z6430,Z2032,Z2032⟩,⟨(R Z2880 u64 64),(R Z7596 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4518 u103 103),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1332,(R Z5727 u103 103),Z1332,Z1332⟩,⟨(R u42 Z2243 42),Z6784,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3024 u27 27),(R Z7762 u64 64),(R Z3024 u27 27),(R Z3024 u27 27)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4725 u124 124),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u78 Z1536 78),(R Z5836 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2497,(R Z7067 u64 64),Z2497,Z2497⟩,Z3352⟩,⟨⟨(R u91 (R u87 Z954 87) 91),Z5338,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨Z1818,Z6094,Z1818,Z1818⟩,⟨(R Z2718 u124 124),(R Z7342 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3725,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z5388,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z6202,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),Z7424,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4125,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1205 u23 23),(R Z5657 u103 103),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2081 u103 103),(R Z6530 u64 64),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2917 57),Z7661,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4551 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1388 91),(R Z5749 u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z6880 u64 64) u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7839 u64 64) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z797 78),Z5108,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u32 Z1614 32),(R Z5860 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2576,(R Z7151 u64 64),Z2576,Z2576⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3778,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5407,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1928,Z6294,Z1928,Z1928⟩,⟨(R u53 Z2762 53),Z7455,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4283,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),Z5686,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2151 42),(R Z6614 u110 110),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2938 121),Z7699,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z618,Z4647,Z618,Z618⟩,⟨Z1447,(R Z5804 u124 124),Z1447,Z1447⟩,⟨(R u47 Z2406 47),(R Z6928 u110 110),(R u47 Z2406 47),(R u47 Z2406 47)⟩,(R Z3208 u110 110)⟩,⟨⟨Z879,(R (R Z5145 u103 103) u124 124),Z879,Z879⟩,⟨(R u65 Z1698 65),Z5974,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,(R Z7223 u110 110),Z2637,Z2637⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3828,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,(R Z5537 u103 103),Z1113,Z1113⟩,⟨(R Z1975 u110 110),Z6362,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2817 53),Z7523,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4488,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1311,(R Z5706 u124 124),Z1311,Z1311⟩,⟨Z2223,(R Z6686 u64 64),Z2223,Z2223⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7739,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4692,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1504 32),Z5823,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2454,(R Z7018 u110 110),Z2454,Z2454⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z913,Z5182,Z913,Z913⟩,⟨(R Z1764 u106 106),Z6046,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2689,(R Z7282 u64 64),Z2689,Z2689⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3866,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1164 87),Z5565,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2044,Z6454,Z2044,Z2044⟩,⟨Z2893,Z7635,Z2893,Z2893⟩⟩,⟨⟨(R Z490 u106 106),(R Z4522 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,(R Z5731 u103 103),Z1337,Z1337⟩,⟨(R u42 Z2258 42),Z6797,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z3039 121),(R Z7786 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4729,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u78 Z1546 78),Z5841,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7091 u110 110),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3359⟩,⟨⟨Z970,Z5356,Z970,Z970⟩,⟨(R u4 Z1828 4),Z6110,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),(R Z7361 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R Z5364 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z6130,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),(R Z7387 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3876,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1177 87),Z5571,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2067,(R Z6478 u110 110),Z2067,Z2067⟩,⟨Z2902,Z7643,Z2902,Z2902⟩⟩,⟨⟨(R Z541 u79 79),(R Z4530 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1370 91),(R Z5737 u103 103),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2290 u106 106),Z6824,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3062,(R Z7807 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z5076,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5846,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2507,(R Z7114 u110 110),Z2507,Z2507⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z5394 u124 124),Z1023,Z1023⟩,⟨(R u53 Z1883 53),(R Z6230 u64 64),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2751 117),(R Z7433 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,Z4134,Z334,Z334⟩,⟨(R u87 Z1218 87),(R Z5662 u103 103),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u121 Z2121 121),Z6550,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),(R Z7674 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4604,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1393 91),Z5792,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u42 Z2354 42),Z6901,(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u1 Z819 1),Z5114,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5866 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2601,(R Z7172 u64 64),Z2601,Z2601⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3786,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1077,Z5417,Z1077,Z1077⟩,⟨Z1945,Z6314,Z1945,Z1945⟩,⟨(R u117 Z2783 117),(R Z7475 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4378 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5692,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u42 Z2160 42),Z6634,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2945 121),(R Z7719 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4669,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1469,(R Z5811 u124 124),Z1469,Z1469⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6938,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,(R Z3258 u111 111)⟩,⟨⟨Z890,Z5163,Z890,Z890⟩,⟨(R u42 Z1723 42),Z5994,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2666,(R Z7234 u110 110),Z2666,Z2666⟩,Z3559⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3835,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,Z5552,Z1124,Z1124⟩,⟨Z1984,(R Z6386 u110 110),Z1984,Z1984⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7538 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4503 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,(R Z5720 u103 103),Z1325,Z1325⟩,⟨(R Z2236 u111 111),Z6714,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2999,(R Z7750 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4706,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1513 32),Z5828,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u47 Z2461 47),(R (R Z7033 u64 64) u110 110),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3323⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z5192,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1789,Z6066,Z1789,Z1789⟩,⟨Z2704,Z7295,Z2704,Z2704⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z5369 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z6150,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),Z7399,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3880,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1181 87),Z5580,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2072,Z6494,Z2072,Z2072⟩,⟨Z2906,Z7650,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4542 u103 103) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1375 91),(R Z5741 u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2295,Z6839,Z2295,Z2295⟩,⟨(R Z3075 u64 64),(R Z7817 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5081,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u87 Z1594 87),(R Z5851 u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7124 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),Z5398,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),Z6262,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),(R Z7440 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4186,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,Z5679,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z6568 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2930 121),(R Z7683 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4620,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1407 32),Z5796,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2362,Z6908,Z2362,Z2362⟩,Z3183⟩,⟨⟨(R u65 Z843 65),(R Z5135 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5870 u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2609,(R Z7187 u64 64),Z2609,Z2609⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3801,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1087,Z5526,Z1087,Z1087⟩,⟨Z1957,Z6330,Z1957,Z1957⟩,⟨(R u117 Z2787 117),(R (R Z7485 u64 64) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4418,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1291,Z5697,Z1291,Z1291⟩,⟨(R u47 Z2194 47),Z6654,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7728 u110 110),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4674,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1476,(R Z5815 u124 124),Z1476,Z1476⟩,⟨(R u47 Z2415 47),(R Z6991 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3292⟩,⟨⟨Z895,Z5168,Z895,Z895⟩,⟨Z1741,Z6010,Z1741,Z1741⟩,⟨Z2675,Z7248,Z2675,Z2675⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3856,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,(R Z5556 u124 124),Z1128,Z1128⟩,⟨(R u47 Z1995 47),Z6418,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2859,(R Z7584 u110 110),Z2859,Z2859⟩⟩,⟨⟨Z436,Z4510,Z436,Z436⟩,⟨Z1329,(R Z5724 u103 103),Z1329,Z1329⟩,⟨(R Z2240 u111 111),Z6749,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3010 57),Z7757,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4718,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u78 Z1532 78),Z5833,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2469,(R Z7052 u64 64),Z2469,Z2469⟩,Z3339⟩,⟨⟨(R u91 Z945 91),Z5332,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1814 u103 103),Z6082,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2715,(R Z7328 u110 110),Z2715,Z2715⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),Z5383,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R Z6168 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),(R Z7410 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3884,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1197 32),(R Z5654 u103 103),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2078 u103 103),(R Z6518 u110 110),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2910,Z7655,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z561 4),(R Z4547 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1379 91),(R Z5746 u103 103),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2339,(R Z6852 u110 110),Z2339,Z2339⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7829 u64 64) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5104 u103 103),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1609 32),Z5856,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7133 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),Z5403,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),(R Z6278 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),Z7448,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4277,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1254 57),Z5683,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2145 42),Z6602,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2934 121),Z7692,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4644,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u91 Z1422 91),Z5801,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2403 47),Z6917,(R u47 Z2403 47),(R u47 Z2403 47)⟩,(R Z3205 u110 110)⟩,⟨⟨Z869,(R Z5140 u103 103),Z869,Z869⟩,⟨(R u65 Z1689 65),Z5962,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z7194,Z2623,Z2623⟩,Z3517⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1098,(R Z5534 u103 103),Z1098,Z1098⟩,⟨(R Z1972 u110 110),(R Z6348 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2807 53),(R Z7518 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4480,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,(R Z5702 u124 124),Z1302,Z1302⟩,⟨Z2213,(R Z6674 u110 110),Z2213,Z2213⟩,⟨(R u57 Z2953 57),Z7735,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4689,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1500,Z5819,Z1500,Z1500⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z7005 u110 110),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z905,Z5174,Z905,Z905⟩,⟨Z1761,Z6034,Z1761,Z1761⟩,⟨Z2680,(R Z7264 u64 64),Z2680,Z2680⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3861,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1160 87),Z5560,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2033,(R Z6434 u110 110),Z2033,Z2033⟩,⟨(R Z2881 u64 64),Z7606,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4519 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1333,(R Z5728 u103 103),Z1333,Z1333⟩,⟨(R u42 Z2245 42),(R Z6789 u110 110),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z3036 121),(R Z7764 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4726 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u78 Z1543 78),Z5837,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2498,Z7070,Z2498,Z2498⟩,Z3353⟩,⟨⟨(R u87 Z956 87),Z5339,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1822 4),(R Z6098 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z7343,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3726,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),Z5389,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1865,Z6206,Z1865,Z1865⟩,⟨(R u117 Z2747 117),Z7425,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z277,Z4126,Z277,Z277⟩,⟨(R u87 Z1209 87),(R Z5658 u103 103),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2082,Z6536,Z2082,Z2082⟩,⟨(R u57 Z2918 57),(R Z7663 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4552 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1389 91),(R (R Z5750 u103 103) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2346 u110 110),Z6884,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7842 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z799 78),Z5109,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u32 Z1617 32),(R Z5861 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2581,(R Z7159 u110 110),Z2581,Z2581⟩,Z3477⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3780,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5408,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1935,Z6298,Z1935,Z1935⟩,⟨(R u53 Z2763 53),(R Z7457 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4309,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),Z5687,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2153 42),Z6622,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u121 Z2939 121),(R Z7701 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z619,Z4648,Z619,Z619⟩,⟨Z1450,Z5806,Z1450,Z1450⟩,⟨(R u47 Z2407 47),(R Z6931 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,(R Z3209 u110 110)⟩,⟨⟨Z882,(R Z5147 u103 103),Z882,Z882⟩,⟨(R u65 Z1700 65),Z5978,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z7227,Z2639,Z2639⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3829,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,(R Z5538 u103 103),Z1114,Z1114⟩,⟨(R Z1976 u110 110),Z6370,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2818 53),Z7525,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4490,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1313,Z5707,Z1313,Z1313⟩,⟨Z2224,(R Z6694 u110 110),Z2224,Z2224⟩,⟨(R u121 Z2977 121),(R Z7740 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4696,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1505,Z5824,Z1505,Z1505⟩,⟨(R u47 Z2455 47),(R Z7021 u64 64),(R u47 Z2455 47),(R u47 Z2455 47)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z914,(R Z5184 u124 124),Z914,Z914⟩,⟨Z1765,Z6050,Z1765,Z1765⟩,⟨Z2693,(R Z7283 u110 110),Z2693,Z2693⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3868,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1165 87),Z5566,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2046,Z6460,Z2046,Z2046⟩,⟨Z2896,Z7638,Z2896,Z2896⟩⟩,⟨⟨Z493,(R Z4523 u103 103),Z493,Z493⟩,⟨Z1338,(R Z5732 u103 103),Z1338,Z1338⟩,⟨Z2267,(R Z6814 u110 110),Z2267,Z2267⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7790 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4730,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R Z1548 u96 96),Z5842,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z7106 u64 64),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3372⟩,⟨⟨(R u4 Z973 4),Z5357,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),Z6114,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),(R Z7366 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z984 4),(R Z5365 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z6138,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R Z7391 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z225,Z3877,Z225,Z225⟩,⟨(R u87 Z1178 87),Z5572,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2068,Z6486,Z2068,Z2068⟩,⟨Z2903,Z7646,Z2903,Z2903⟩⟩,⟨⟨Z546,(R Z4535 u103 103),Z546,Z546⟩,⟨(R u91 Z1372 91),(R Z5738 u103 103),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6825 u110 110),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3072,(R Z7811 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5077 u103 103),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u15 Z1569 15),Z5848,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),Z5395,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1885 53),Z6234,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),Z7434,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4165,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1221,Z5673,Z1221,Z1221⟩,⟨(R u121 Z2123 121),(R Z6554 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),(R Z7677 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4608,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,(R Z5793 u124 124),Z1394,Z1394⟩,⟨Z2356,Z6902,Z2356,Z2356⟩,(R Z3180 u64 64)⟩,⟨⟨(R u1 Z825 1),(R Z5127 u103 103),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5867 u124 124),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2602,Z7173,Z2602,Z2602⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3787,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1079,(R Z5521 u103 103),Z1079,Z1079⟩,⟨Z1948,Z6318,Z1948,Z1948⟩,⟨(R u117 Z2784 117),(R Z7478 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4394,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),Z5693,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2161 42),(R Z6638 u110 110),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z2946,(R Z7722 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z635 78),Z4670,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1470,Z5812,Z1470,Z1470⟩,⟨(R u47 Z2412 47),(R Z6942 u110 110),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3259⟩,⟨⟨Z891,Z5164,Z891,Z891⟩,⟨(R u42 Z1726 42),Z5998,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2667,(R Z7237 u64 64),Z2667,Z2667⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3837,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,Z5553,Z1125,Z1125⟩,⟨(R u47 Z1985 47),Z6394,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u117 Z2843 117),(R Z7560 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4504 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1326,(R Z5721 u103 103),Z1326,Z1326⟩,⟨(R Z2237 u111 111),Z6716,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3000 57),(R Z7753 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4707,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1515 32),(R Z5829 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u47 Z2463 47),(R Z7036 u64 64),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3325⟩,⟨⟨(R Z941 u27 27),Z5328,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1790,Z6070,Z1790,Z1790⟩,⟨Z2705,Z7298,Z2705,Z2705⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R Z5370 u103 103) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z6154 u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),Z7401,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3881,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1182,Z5583,Z1182,Z1182⟩,⟨Z2073,Z6502,Z2073,Z2073⟩,⟨Z2907,(R Z7651 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4544 u103 103) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1376 91),(R Z5742 u103 103),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u47 Z2296 47),(R Z6844 u110 110),(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨(R Z3077 u64 64),(R Z7819 u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z5083,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u91 (R u87 Z1597 87) 91),Z5852,(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7128,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3745,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1044 u23 23),Z5399,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u117 Z1905 117),Z6266,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2756 53),(R Z7443 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4187,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),Z5680,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2138 42),Z6570,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2931 121),(R (R Z7684 u64 64) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4624,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1412 32),Z5797,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u42 Z2365 42),Z6909,(R u42 Z2365 42),(R u42 Z2365 42)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u65 Z845 65),Z5136,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z5871,Z1659,Z1659⟩,⟨Z2611,Z7191,Z2611,Z2611⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3803,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,(R Z5529 u124 124),Z1088,Z1088⟩,⟨Z1962,(R Z6334 u110 110),Z1962,Z1962⟩,⟨(R u117 Z2788 117),(R Z7488 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z384,Z4419,Z384,Z384⟩,⟨Z1296,Z5698,Z1296,Z1296⟩,⟨(R u47 Z2196 47),(R Z6658 u110 110),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2950 57),(R (R Z7729 u64 64) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4676,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1495,Z5816,Z1495,Z1495⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6992,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3293⟩,⟨⟨Z897,(R Z5169 u124 124),Z897,Z897⟩,⟨Z1744,(R Z6014 u110 110),Z1744,Z1744⟩,⟨Z2677,(R Z7253 u110 110),Z2677,Z2677⟩,Z3569⟩⟩,⟨⟨⟨Z175,Z3858,Z175,Z175⟩,⟨(R u87 Z1156 87),Z5557,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2000,Z6422,Z2000,Z2000⟩,⟨Z2869,(R Z7587 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z440,Z4511,Z440,Z440⟩,⟨Z1330,(R Z5725 u103 103),Z1330,Z1330⟩,⟨(R Z2241 u111 111),Z6781,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3011 57),(R Z7758 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4719,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1533,Z5834,Z1533,Z1533⟩,⟨Z2472,Z7053,Z2472,Z2472⟩,Z3341⟩,⟨⟨(R u91 (R u87 Z948 87) 91),Z5333,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨Z1815,(R Z6086 u110 110),Z1815,Z1815⟩,⟨(R Z2716 u124 124),Z7332,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3713,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),Z5386,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),Z6174,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),(R Z7419 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3886,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u32 Z1200 32),(R Z5655 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2079 u103 103),(R Z6519 u110 110),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2911,(R Z7656 u110 110),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z563 4),(R Z4548 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1384 91),(R (R Z5747 u103 103) u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6862 u64 64),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7833 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5106,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1611 32),Z5858,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2560,(R Z7136 u64 64),Z2560,Z2560⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3775,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),Z5404,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1919 u103 103),(R Z6280 u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2760 53),(R Z7449 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4279,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1256 u27 27),(R Z5684 u124 124),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u42 Z2147 42),Z6606,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z2936 121),(R Z7693 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z613 15),Z4645,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u91 Z1423 91),Z5802,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2404 47),Z6920,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3206⟩,⟨⟨Z875,(R Z5141 u103 103),Z875,Z875⟩,⟨(R u65 Z1692 65),Z5966,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z7198 u110 110),Z2634,Z2634⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1100,(R Z5535 u103 103),Z1100,Z1100⟩,⟨Z1973,Z6354,Z1973,Z1973⟩,⟨(R u53 Z2808 53),(R Z7521 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4481,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1305,Z5703,Z1305,Z1305⟩,⟨Z2217,Z6682,Z2217,Z2217⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7736,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4690,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1501 32),Z5821,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z7008 u64 64),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z908,Z5176,Z908,Z908⟩,⟨(R Z1762 u106 106),Z6038,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2681,(R Z7271 u64 64),Z2681,Z2681⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3862,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1161 87),Z5562,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2038,(R Z6446 u64 64),Z2038,Z2038⟩,⟨(R Z2883 u64 64),Z7633,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4520 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1335,(R (R Z5729 u103 103) u124 124),Z1335,Z1335⟩,⟨(R u42 Z2254 42),(R Z6792 u64 64),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z3037 121),(R (R Z7765 u64 64) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4727 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1544,Z5838,Z1544,Z1544⟩,⟨Z2499,(R Z7078 u110 110),Z2499,Z2499⟩,Z3355⟩,⟨⟨(R u91 Z958 91),(R Z5352 u103 103),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1825 4),Z6102,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),Z7353,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3729,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z5390,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z6214,Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z7426,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z304 u23 23),Z4127,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u87 Z1211 87),(R Z5659 u103 103),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2083,Z6538,Z2083,Z2083⟩,⟨(R u57 Z2920 57),(R Z7666 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4594,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1390 91),(R (R Z5751 u103 103) u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u42 Z2349 42),Z6886,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7845 u64 64) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5111,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1618 32),Z5862,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2582,(R Z7162 u64 64),Z2582,Z2582⟩,Z3481⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3782,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),Z5411,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6302,Z1937,Z1937⟩,⟨(R u117 Z2780 117),(R Z7460 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4310,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),Z5689,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2154 42),(R Z6626 u64 64),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2942 121),(R Z7704 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4652,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1453,Z5807,Z1453,Z1453⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6935,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3211⟩,⟨⟨Z885,Z5158,Z885,Z885⟩,⟨Z1712,Z5982,Z1712,Z1712⟩,⟨Z2660,Z7229,Z2660,Z2660⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1116,(R (R Z5539 u103 103) u124 124),Z1116,Z1116⟩,⟨(R u47 Z1979 47),Z6374,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u53 Z2820 53),(R Z7527 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4491,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1314,(R Z5717 u103 103),Z1314,Z1314⟩,⟨Z2225,(R (R Z6698 u64 64) u110 110),Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z7743,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4700 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1507,(R Z5825 u124 124),Z1507,Z1507⟩,⟨(R u47 Z2456 47),(R Z7023 u110 110),(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3317⟩,⟨⟨Z915,Z5186,Z915,Z915⟩,⟨Z1782,Z6054,Z1782,Z1782⟩,⟨Z2696,(R Z7286 u64 64),Z2696,Z2696⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3873,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1174 87),Z5567,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2052,Z6462,Z2052,Z2052⟩,⟨Z2899,(R Z7639 u110 110),Z2899,Z2899⟩⟩,⟨⟨(R Z517 u27 27),(R Z4524 u103 103),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1339,(R Z5734 u103 103),Z1339,Z1339⟩,⟨Z2273,Z6820,Z2273,Z2273⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7793 u64 64) u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4731,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1553,Z5843,Z1553,Z1553⟩,⟨(R (R Z2503 u110 110) u111 111),Z7107,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3373⟩,⟨⟨(R u4 Z976 4),Z5359,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),Z6118,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),(R Z7369 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31256 ok31256)
