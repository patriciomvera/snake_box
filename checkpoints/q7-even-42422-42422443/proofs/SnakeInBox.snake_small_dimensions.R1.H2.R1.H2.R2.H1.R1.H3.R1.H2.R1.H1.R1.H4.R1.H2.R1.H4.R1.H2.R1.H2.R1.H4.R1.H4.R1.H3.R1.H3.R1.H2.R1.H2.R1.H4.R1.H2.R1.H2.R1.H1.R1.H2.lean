import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s27789 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666437472300) (lf 1153040265822011472) (lf 90117)) (node (lf 12550791339) (lf 139646433148972) (lf 12550791339) (lf 12550791339)) (node (lf 44535523156041) (lf 124808529051668) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859795) (lf 108864402407444) (lf 1859795) (lf 1859795))) (node (node (lf 1384601) (lf 981886979388424197) (lf 1384601) (lf 1384601)) (node (lf 4093943829) (lf 9371981913024715604014) (lf 4093943829) (lf 4093943829)) (node (lf 104576584825607806998102042) (lf 1044959919931719728) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675216444) (lf 140747555438614) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14161207443) (lf 1144027563976278094) (lf 14161207443) (lf 14161207443)) (node (lf 139650796044462) (lf 8412697194487219961932) (lf 139650796044462) (lf 139650796044462)) (node (lf 8707908163813707907236) (lf 8560081960708442816524) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211559) (lf 7969930276531855818784) (lf 3211559) (lf 3211559))) (node (node (lf 270353) (lf 1144040758250029158) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 9371981937213971415130) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 1153012773601722382) (lf 2056431) (lf 2056431)) (node (lf 3244381) (lf 8191291214212866113584) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1597575) (lf 125353386082348) (lf 1597575) (lf 1597575)) (node (lf 26941189349391) (lf 138546787516460) (lf 26941189349391) (lf 26941189349391)) (node (lf 941365585509941392) (lf 1022413882771505178) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007269) (lf 8191048005539336503318) (lf 2007269) (lf 2007269))) (node (node (lf 13624270987) (lf 1135009369605242938) (lf 13624270987) (lf 13624270987)) (node (lf 16577454231) (lf 927843783591706682) (lf 16577454231) (lf 16577454231)) (node (lf 69825364451407) (lf 1022431477239513148) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358953151) (lf 855785094605373466) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3825410069) (lf 138547391594582) (lf 3825410069) (lf 3825410069)) (node (lf 1613893) (lf 9372062994310682837068) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1153043559793541132) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 7674638258362913259556) (lf 3424565) (lf 3424565))) (node (node (lf 125355399856260) (lf 1144050653720461432) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 9372081021903331885156) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 999903580411117582) (lf 8389500973) (lf 8389500973)) (node (lf 3228009) (lf 140750240546872) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1105927) (lf 139646903238700) (lf 1105927) (lf 1105927)) (node (lf 8781442908838841073806) (lf 918829987267182638) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16376332498) (lf 1022435873407041568) (lf 16376332498) (lf 16376332498)) (node (lf 13872496543863466164312) (lf 1153012774138593302) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7600842263877932630150) (lf 112159246647372) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136351858360472) (lf 8486484160886587736122) (lf 136351858360472) (lf 136351858360472)) (node (lf 14966988961) (lf 1022435876628267088) (lf 14966988961) (lf 14966988961)) (node (lf 3260675) (lf 855780696961450016) (lf 3260675) (lf 3260675))) (node (node (lf 6107389979) (lf 1117012563415990362) (lf 6107389979) (lf 6107389979)) (node (lf 98530627489893313900199942) (lf 1035941171509903438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 7231799294908138962958) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227973) (lf 6789194543922755797030) (lf 3227973) (lf 3227973))) (node (node (lf 8486285992611741450374) (lf 1144009971319816236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062963875027697860) (lf 1022408384273760268) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449731119) (lf 8191327224318187470862) (lf 7449731119) (lf 7449731119)) (node (lf 3391859) (lf 8191327249606954909756) (lf 3391859) (lf 3391859)))) (node (node (node (lf 598033) (lf 1035923580867362862) (lf 598033) (lf 598033)) (node (lf 11879694480) (lf 1116988373153267758) (lf 11879694480) (lf 11879694480)) (node (lf 66526426882073) (lf 1022413883576811558) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360888) (lf 8191201127926667378710) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11879456911) (lf 981897977524863054) (lf 11879456911) (lf 11879456911)) (node (lf 499771) (lf 1144016568390123578) (lf 499771) (lf 499771)) (node (lf 1892579) (lf 7231844329804901122060) (lf 1892579) (lf 1892579)) (node (lf 3260685) (lf 8191201133424225517600) (lf 3260685) (lf 3260685))) (node (node (lf 2214813719) (lf 1135032458745249797) (lf 2214813719) (lf 2214813719)) (node (lf 5436416069) (lf 125351842578518) (lf 5436416069) (lf 5436416069)) (node (lf 1007725) (lf 6789122473134578204686) (lf 1007725) (lf 1007725)) (node (lf 3260753) (lf 7674692308155511570480) (lf 3260753) (lf 3260753))) (node (node (lf 11879653541) (lf 112157702848556) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644899552838074382) (lf 1022431474152505358) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974965) (lf 828750296124751892) (lf 974965) (lf 974965)) (node (lf 3441021) (lf 1153035866970128452) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155655) (lf 113254932512773) (lf 1153043564356943952) (lf 155655)) (node (lf 33538393350181) (lf 1135026961187029036) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843418185) (lf 17181728788) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 999907975236206612) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 1026922978682372154) (lf 1138699) (lf 1138699)) (node (lf 11363716799950563344404) (lf 9298276001523035996206) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1126021967331803290) (lf 140754334122032) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304224653501) (lf 6493974574551758274586) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1243006692703223812) (lf 119855827861590) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3825606689) (lf 9371927886321861476428) (lf 3825606689) (lf 3825606689)) (node (lf 57731273252903) (lf 1153022669072302092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 1153035864554209312) (lf 3375405) (lf 3375405))) (node (node (lf 2617548835) (lf 138546787516421) (lf 2617548835) (lf 2617548835)) (node (lf 6107521091) (lf 9298276025712291807322) (lf 6107521091) (lf 6107521091)) (node (lf 1859755) (lf 7674638246268285353998) (lf 1859755) (lf 1859755)) (node (lf 3514795) (lf 140749300269104) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 8926396460) (lf 1335443) (lf 1335443)) (node (lf 11142328842871013457934) (lf 1144052852273938476) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 5839151123) (lf 1022425977399590938) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 6936696430122569564182) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652990688889487364) (lf 927853682350473292) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107989974287270038) (lf 927843785336537146) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6376054863) (lf 999902478013808700) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099734106334) (lf 1153029267081691162) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5973155865) (lf 139646903238742) (lf 5973155865) (lf 5973155865)) (node (lf 13758931139) (lf 113257214558286) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642343) (lf 792711602964168718) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440955) (lf 1153018272636338212) (lf 3440955) (lf 3440955))) (node (node (lf 56628003282983) (lf 1144052852273938439) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388872717) (lf 9298276032309361573990) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 8191237152325639897102) (lf 16980484301) (lf 16980484301)) (node (lf 3391851) (lf 1153035866164822072) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 918829990421299246) (lf 581639) (lf 581639)) (node (lf 3288719405) (lf 9150503890549486485550) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587159) (lf 140752723378208) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956300009) (lf 8191147084731138834454) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1140973581) (lf 1117004866834595916) (lf 1140973581) (lf 1140973581)) (node (lf 11585104750433446215706) (lf 9371927876426256826426) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 17248755873) (lf 140752723771472) (lf 17248755873) (lf 17248755873)) (node (lf 3514795) (lf 8560081971703559094304) (lf 3514795) (lf 3514795))) (node (node (lf 14698111115) (lf 1135026961925505114) (lf 14698111115) (lf 14698111115)) (node (lf 127007486189767) (lf 1135020364117442638) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 8191029986742780477454) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342663) (lf 1153022670817132582) (lf 3342663) (lf 3342663))) (node (node (lf 3825541159) (lf 981886979388424236) (lf 3825541159) (lf 3825541159)) (node (lf 1062963875027648652) (lf 124807321583628) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718415) (lf 8560289127390813863950) (lf 17114718415) (lf 17114718415)) (node (lf 3252619) (lf 1153049060572987452) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869320014184452) (lf 95666572230702) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 483379) (lf 981880383795314734) (lf 483379) (lf 483379)) (node (lf 1777865) (lf 936839988602601510) (lf 1777865) (lf 1777865)) (node (lf 9445854496202495295672) (lf 1044939577221775382) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14026940557) (lf 1035941170838618117) (lf 14026940557) (lf 14026940557)) (node (lf 8389107771) (lf 927853679196356684) (lf 8389107771) (lf 8389107771)) (node (lf 57731139018789) (lf 8560009903114404757516) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 104464342810656) (lf 3178773) (lf 3178773))) (node (node (lf 6375612439) (lf 1144039658604183652) (lf 6375612439) (lf 6375612439)) (node (lf 7047094345) (lf 1135033558256894038) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 7305631307199385174030) (lf 909387) (lf 909387)) (node (lf 3490135) (lf 1153024870511509552) (lf 3490135) (lf 3490135))) (node (node (lf 15637815465) (lf 113255469662252) (lf 15637815465) (lf 15637815465)) (node (lf 122609573945487) (lf 124804636262420) (lf 122609573945487) (lf 122609573945487)) (node (lf 974931) (lf 999887084514967572) (lf 974931) (lf 974931)) (node (lf 3359103) (lf 8191291226307494019142) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926183468) (lf 1153049062452035672) (lf 77978150488493595035746308)) (node (lf 90671650296583557193433100) (lf 1117018059967332396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 101553901283135817486237712) (lf 1022413882503069718) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 140752387293204) (lf 8389566565) (lf 8389566565))) (node (node (lf 5033271307) (lf 102262098051077) (lf 5033271307) (lf 5033271307)) (node (lf 12819308711) (lf 918836584336949306) (lf 12819308711) (lf 12819308711)) (node (lf 191321265094732) (lf 1022431476971077688) (lf 191321265094732) (lf 191321265094732)) (node (lf 1139548161054703804) (lf 7674566195271317061658) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10256777027746147745798) (lf 126452763508822) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 175925618933792) (lf 9298185946023162839116) (lf 175925618933792) (lf 175925618933792)) (node (lf 131407277777095) (lf 882809989965053964) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506477) (lf 1044923081460252704) (lf 3506477) (lf 3506477))) (node (node (lf 8338730055520019054755) (lf 139646433361925) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698520779) (lf 9150621013826612281444) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 855785093800067086) (lf 7584194661) (lf 7584194661)) (node (lf 3457381) (lf 8191201146618365050936) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 136348368306220) (lf 1089541) (lf 1089541)) (node (lf 97318524510351) (lf 8043618181331607306286) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728707) (lf 1022408385615937568) (lf 1728707) (lf 1728707)) (node (lf 17114800375) (lf 7674566193072293806102) (lf 17114800375) (lf 17114800375))) (node (node (lf 13758505101) (lf 112159246434380) (lf 13758505101) (lf 13758505101)) (node (lf 1515577) (lf 981886979388653626) (lf 1515577) (lf 1515577)) (node (lf 17114587355) (lf 140754334220348) (lf 17114587355) (lf 17114587355)) (node (lf 9408965512754617893054) (lf 8191291202118238208026) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416458905) (lf 1035947769988956250) (lf 12416458905) (lf 12416458905)) (node (lf 15369609413) (lf 8412697195586731589710) (lf 15369609413) (lf 15369609413)) (node (lf 66527500754985) (lf 140747017977870) (lf 66527500754985) (lf 66527500754985)) (node (lf 3350935) (lf 8191201135623248773156) (lf 3350935) (lf 3350935))) (node (node (lf 10847144904496058220550) (lf 927837185984806956) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827885064449117683724) (lf 1144050653250650224) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523751535) (lf 8191246159524894654478) (lf 8523751535) (lf 8523751535)) (node (lf 3375473) (lf 140750240579644) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1630343) (lf 95666437799982) (lf 1630343) (lf 1630343)) (node (lf 7583703087) (lf 927837188266770478) (lf 7583703087) (lf 7583703087)) (node (lf 47834326425623) (lf 846766896543399972) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283577) (lf 855785094336938006) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2214731789) (lf 1135019265344110668) (lf 2214731789) (lf 2214731789)) (node (lf 103916399648923) (lf 9298185936127558189114) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752388292768) (lf 720652908340871180) (lf 140752388292768) (lf 140752388292768)) (node (lf 3211529) (lf 7231952427191074488352) (lf 3211529) (lf 3211529))) (node (node (lf 12684894363) (lf 1035953265466703877) (lf 12684894363) (lf 12684894363)) (node (lf 1035937878814244998) (lf 9372081009808703979598) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020816129425608) (lf 6493947546356924235790) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408207) (lf 1153040263003439142) (lf 3408207) (lf 3408207))) (node (node (lf 7046766629) (lf 1116994970222805036) (lf 7046766629) (lf 7046766629)) (node (lf 44535523139599) (lf 1022401787338113038) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129722499121) (lf 720658405899026452) (lf 62129722499121) (lf 62129722499121)) (node (lf 3449251) (lf 1044953873557291096) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646727) (lf 1135002771930857479) (lf 1646727) (lf 1646727)) (node (lf 1466515) (lf 8486529190285791756334) (lf 1466515) (lf 1466515)) (node (lf 16711885001) (lf 1022418282294476848) (lf 16711885001) (lf 16711885001)) (node (lf 1007675) (lf 891795195766030358) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 113258758275150) (lf 1204243) (lf 1204243)) (node (lf 8389107757) (lf 9371873843126332932172) (lf 8389107757) (lf 8389107757)) (node (lf 107598678076771388835266596) (lf 8191093036038052151308) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326229) (lf 7674728328156437577760) (lf 3326229) (lf 3326229))) (node (node (lf 6375563279) (lf 126452897808486) (lf 6375563279) (lf 6375563279)) (node (lf 14564270279) (lf 1135043453861691478) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 8560009904213916385294) (lf 614443) (lf 614443)) (node (lf 3342681) (lf 140750240481328) (lf 3342681) (lf 3342681))) (node (node (lf 3959791659) (lf 1117005965339246636) (lf 3959791659) (lf 3959791659)) (node (lf 131406606491791) (lf 124805710135316) (lf 131406606491791) (lf 131406606491791)) (node (lf 111830139851395718072385586) (lf 104465416192020) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3473791) (lf 8560262136579375169606) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597573) (lf 119855827861548) (lf 1597573) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 1117019159478976556) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448525) (lf 1022431474689376278) (lf 14027448525) (lf 14027448525)) (node (lf 16712114405) (lf 855768601662275606) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476770955) (lf 1116994971095728186) (lf 11476770955) (lf 11476770955)) (node (lf 16577405079) (lf 918836586081779770) (lf 16577405079) (lf 16577405079)) (node (lf 1826911) (lf 882808887701962812) (lf 1826911) (lf 1826911)) (node (lf 1720444884832141406) (lf 855780696558796826) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 2214797335) (lf 136347495612421) (lf 2214797335) (lf 2214797335)) (node (lf 13624713411) (lf 1117004865827897420) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 8560226075896518934540) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 1153049058693939232) (lf 3457327) (lf 3457327))) (node (node (lf 125905424130211) (lf 1135043453861691397) (lf 125905424130211) (lf 125905424130211)) (node (lf 13893197963) (lf 1135032458745348196) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 8191201123528620867598) (lf 8389501029) (lf 8389501029)) (node (lf 3408231) (lf 936853188446388280) (lf 3408231) (lf 3408231)))) (node (node (node (lf 565253) (lf 138547391594540) (lf 565253) (lf 565253)) (node (lf 131403519221903) (lf 9150422825756193669166) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564352197) (lf 1022420480244023328) (lf 14564352197) (lf 14564352197)) (node (lf 2089207) (lf 1153009475603660822) (lf 2089207) (lf 2089207))) (node (node (lf 5301985295) (lf 1035940071326973957) (lf 5301985295) (lf 5301985295)) (node (lf 8120639529) (lf 1116994970223034426) (lf 8120639529) (lf 8120639529)) (node (lf 14967054545) (lf 1022435875957178438) (lf 14967054545) (lf 14967054545)) (node (lf 17249050873) (lf 6789140497428692369440) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959644179) (lf 119855828041818) (lf 3959644179) (lf 3959644179)) (node (lf 56630687899719) (lf 8486529207877977800782) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 6493929531958414721038) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473729) (lf 8191237164420267802660) (lf 3473729) (lf 3473729))) (node (node (lf 11745419427) (lf 1035923578652311596) (lf 11745419427) (lf 11745419427)) (node (lf 130306155323589) (lf 124803965157388) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927759) (lf 936826793993306126) (lf 7449927759) (lf 7449927759)) (node (lf 3482023) (lf 8191246184813662093372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 204805) (lf 1026916379263352837) (lf 204805) (lf 204805)) (node (lf 91882494582086001678942224) (lf 981880382318886958) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 1022431475628900388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185273) (lf 1153022669743390742) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5436088337) (lf 1144026464598868044) (lf 5436088337) (lf 5436088337)) (node (lf 9224227824150619963546) (lf 9298194943326812946490) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843875) (lf 999876089398591500) (lf 843875) (lf 843875)) (node (lf 3326217) (lf 8560118000500578123808) (lf 3326217) (lf 3326217))) (node (node (lf 12617777306) (lf 125353386180708) (lf 12617777306) (lf 12617777306)) (node (lf 4899528773) (lf 1117012562409111638) (lf 4899528773) (lf 4899528773)) (node (lf 1117020816129196200) (lf 7674539167076483022862) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3539279) (lf 7231952435987167510576) (lf 3539279) (lf 3539279))) (node (node (lf 11342766245) (lf 112155958018092) (lf 11342766245) (lf 11342766245)) (node (lf 52232104501263) (lf 846754801915494414) (lf 52232104501263) (lf 52232104501263)) (node (lf 111225344864161882050265136) (lf 792718200033984532) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3219847) (lf 8191246189211708604484) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646725) (lf 918836587625283642) (lf 1646725) (lf 1646725)) (node (lf 3825623077) (lf 9371972905825460846638) (lf 3825623077) (lf 3825623077)) (node (lf 104576584825608357357961290) (lf 936845486160740400) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056379) (lf 936831192039817238) (lf 2056379) (lf 2056379))) (node (node (lf 5570207763) (lf 1135020364117164037) (lf 5570207763) (lf 5570207763)) (node (lf 12819325103) (lf 112157702930508) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 7231916387398939181068) (lf 134705812644005) (lf 134705812644005)) (node (lf 3490079) (lf 891800693324169248) (lf 3490079) (lf 3490079))) (node (node (lf 1288081172622131214) (lf 1135033558861054054) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 15638012101) (lf 1026940569324912730) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 1153011674090078222) (lf 2056429) (lf 2056429)) (node (lf 3473755) (lf 7674737344151785357360) (lf 3473755) (lf 3473755))) (node (node (lf 3154468875) (lf 125351037157420) (lf 3154468875) (lf 3154468875)) (node (lf 8781650092566125297806) (lf 124807186710548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007219) (lf 140749299908628) (lf 2007219) (lf 2007219)) (node (lf 9060401157) (lf 8560289158177139441734) (lf 9060401157) (lf 9060401157)))))) (node (node (node (node (node (lf 286725) (lf 95666571690028) (lf 999913472794525776) (lf 286725)) (node (lf 11745452171) (lf 1026940568519524396) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 15234465812) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 114361960628244) (lf 1859763) (lf 1859763))) (node (node (lf 1646745) (lf 981886982274367546) (lf 1646745) (lf 1646745)) (node (lf 7852040213) (lf 1116988373153480750) (lf 7852040213) (lf 7852040213)) (node (lf 122610245066907) (lf 140749300326448) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088513050138345532) (lf 8560289131788860375062) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013756563) (lf 1144027564110495822) (lf 12013756563) (lf 12013756563)) (node (lf 4094107697) (lf 981896876469731404) (lf 4094107697) (lf 4094107697)) (node (lf 9003056068993060733092) (lf 1153018271025725452) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 936836689597956128) (lf 3227943) (lf 3227943))) (node (node (lf 1319065) (lf 136347495825413) (lf 1319065) (lf 1319065)) (node (lf 5302231115) (lf 1117012562409291866) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 6789194530728616263694) (lf 1958091) (lf 1958091)) (node (lf 3277149) (lf 1153035865627951152) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1204363) (lf 126450682658821) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 139646433361964) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 1022418280818081818) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1153006177068728342) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 1135009369739460666) (lf 11476885643) (lf 11476885643)) (node (lf 16577257623) (lf 8043708259921224646714) (lf 16577257623) (lf 16577257623)) (node (lf 6376087631) (lf 972880880249536572) (lf 6376087631) (lf 6376087631)) (node (lf 141304358887647) (lf 1153024869035114522) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 5972893717) (lf 138546787303431) (lf 5972893717) (lf 5972893717)) (node (lf 11953832472922519257092) (lf 9372081008709192351820) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243941) (lf 1153049057351761932) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 792723700545093668) (lf 3473717) (lf 3473717))) (node (node (lf 125355601207428) (lf 1144050653854679160) (lf 125355601207428) (lf 125355601207428)) (node (lf 44535388921869) (lf 1117019159479058534) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 140750240202766) (lf 7315497005) (lf 7315497005)) (node (lf 3309929) (lf 7969885253729721565240) (lf 3309929) (lf 3309929)))) (node (node (node (lf 122887) (lf 139647037456428) (lf 122887) (lf 122887)) (node (lf 8781505959783715651726) (lf 8043699246124900122670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134154915823812) (lf 124805307924512) (lf 134154915823812) (lf 134154915823812)) (node (lf 13872496543863466164280) (lf 6789194535126662774806) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 927837190414786694) (lf 1117004865827602437) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1531963) (lf 981886980865081402) (lf 1531963) (lf 1531963)) (node (lf 17248805025) (lf 999913473130086480) (lf 17248805025) (lf 17248805025)) (node (lf 3293443) (lf 7674638256163890004000) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 1135026961187028997) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 9298194954321929224270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487591464) (lf 7305586271203111387150) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260741) (lf 8560081975002093977638) (lf 3260741) (lf 3260741))) (node (node (lf 1384489) (lf 918836583665713196) (lf 1384489) (lf 1384489)) (node (lf 936861435992506508) (lf 1022413881831981068) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718439) (lf 1153040261392826382) (lf 17114718439) (lf 17114718439)) (node (lf 3424627) (lf 1153040264479834172) (lf 3424627) (lf 3424627)))) (node (node (node (lf 335897) (lf 95665028186117) (lf 335897) (lf 335897)) (node (lf 97318457376912) (lf 1135002771931185198) (lf 97318457376912) (lf 97318457376912)) (node (lf 1549287205854838808) (lf 1022418281623388198) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 9445854497302812229816) (lf 1153024868766679062) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14026940559) (lf 1026933971449659397) (lf 14026940559) (lf 14026940559)) (node (lf 4094124077) (lf 9298276008120105762874) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 7674566187574735667212) (lf 1859779) (lf 1859779)) (node (lf 3326221) (lf 1153024869437767712) (lf 3326221) (lf 3326221))) (node (node (lf 2214813711) (lf 1135032459349426276) (lf 2214813711) (lf 2214813711)) (node (lf 5973286981) (lf 1144039658134208598) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 6936696425724523053070) (lf 893003) (lf 893003)) (node (lf 3342673) (lf 7969840213335401267248) (lf 3342673) (lf 3342673))) (node (node (lf 12416524453) (lf 1117004865827602476) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945543) (lf 999877189246369806) (lf 122609573945543) (lf 122609573945543)) (node (lf 958547) (lf 846764694902669332) (lf 958547) (lf 958547)) (node (lf 3473789) (lf 140750642446404) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548871) (lf 113258623778860) (lf 1153049061915164752) (lf 548871)) (node (lf 26941055082509) (lf 1144034160575987756) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 1022401787874983958) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389599349) (lf 999913472794427412) (lf 8389599349) (lf 8389599349))) (node (node (lf 1006739467) (lf 1035930175722176517) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950965997588) (lf 9372062977818008420398) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1126020317460381850) (lf 846777891659677752) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606975724) (lf 855771900465643546) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1237015) (lf 125351037157381) (lf 1237015) (lf 1237015)) (node (lf 175925887434800) (lf 8486529206778466173004) (lf 175925887434800) (lf 175925887434800)) (node (lf 108203214782563847118798918) (lf 855787292689137676) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391789) (lf 8560262115688654241824) (lf 3391789) (lf 3391789))) (node (node (lf 3422871587) (lf 138547391594608) (lf 3422871587) (lf 3422871587)) (node (lf 6107521035) (lf 9372063002007264231514) (lf 6107521035) (lf 6107521035)) (node (lf 1663147) (lf 8191147080333092323342) (lf 1663147) (lf 1663147)) (node (lf 3375461) (lf 1153043562209460272) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 7516553223) (lf 1597587) (lf 1597587)) (node (lf 11142328842871013425166) (lf 7527109347266800336942) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 6107586627) (lf 1022431474957811738) (lf 6107586627) (lf 6107586627)) (node (lf 8523800679) (lf 855771900197208086) (lf 8523800679) (lf 8523800679))) (node (node (lf 9887797105876965343236) (lf 112155958018053) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1107986675349635222) (lf 9150512904345811009594) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8523604055) (lf 1022439173821022268) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106302) (lf 7674737332057157451802) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10805780631) (lf 139647037456470) (lf 10805780631) (lf 10805780631)) (node (lf 125907840311491) (lf 1117005965339312206) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 104463134261262) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473723) (lf 828752497564123172) (lf 3473723) (lf 3473723))) (node (node (lf 56628003266595) (lf 1144052852877934716) (lf 56628003266595) (lf 56628003266595)) (node (lf 51132727140365) (lf 9372063008604333998182) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554371768524) (lf 1153029266276384782) (lf 138554371768524) (lf 138554371768524)) (node (lf 3457387) (lf 8191327247407931654200) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1171591) (lf 927837185984806917) (lf 1171591) (lf 1171591)) (node (lf 62125695688749) (lf 9298077843139431333934) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 1022408385884373028) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956299961) (lf 8560081966206000955414) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214731791) (lf 1135019264605519877) (lf 2214731791) (lf 2214731791)) (node (lf 94905178115550791936065562) (lf 8486529196882861523002) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17248690337) (lf 140753059471464) (lf 17248690337) (lf 17248690337)) (node (lf 3547567) (lf 1153018272367902752) (lf 3547567) (lf 3547567))) (node (node (lf 14698373275) (lf 1144034160575987717) (lf 14698373275) (lf 14698373275)) (node (lf 127007486173379) (lf 1144027563506401358) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835915945) (lf 8559964868217642598414) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375437) (lf 1153024869840420902) (lf 3375437) (lf 3375437))) (node (node (lf 7046766631) (lf 1026922976333217836) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 1022431474018287628) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 1153043559927758862) (lf 17114718383) (lf 17114718383)) (node (lf 3375481) (lf 999907981678854214) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1187975) (lf 1116988374025961518) (lf 1187975) (lf 1187975)) (node (lf 417811) (lf 9150566940944269787182) (lf 417811) (lf 417811)) (node (lf 2040025) (lf 1022431475763118118) (lf 2040025) (lf 2040025)) (node (lf 1024123) (lf 140750240268310) (lf 1024123) (lf 1024123))) (node (node (lf 11879587985) (lf 1035941172919189582) (lf 11879587985) (lf 11879587985)) (node (lf 68723570860077) (lf 927853680941187148) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280644) (lf 7231862344203410636812) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195157) (lf 999903581619077152) (lf 3195157) (lf 3195157))) (node (node (lf 6375612431) (lf 1144039658738401380) (lf 6375612431) (lf 6375612431)) (node (lf 7047159881) (lf 136347495825494) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 7674566188674247294990) (lf 909355) (lf 909355)) (node (lf 3178841) (lf 936853187909517360) (lf 3178841) (lf 3178841))) (node (node (lf 15637881001) (lf 1026933971449659436) (lf 15637881001) (lf 15637881001)) (node (lf 122609439695047) (lf 124804904730644) (lf 122609439695047) (lf 122609439695047)) (node (lf 974899) (lf 1044923081459761172) (lf 974899) (lf 974899)) (node (lf 3383707) (lf 8560226107782356140102) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 9060401196) (lf 140752387293276) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 1135032458745249836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716465226540220432) (lf 846759199962005526) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1024117) (lf 140753058463764) (lf 1024117) (lf 1024117))) (node (node (lf 1812062219) (lf 102263507779642) (lf 1812062219) (lf 1812062219)) (node (lf 12819308695) (lf 8043699252721969889338) (lf 12819308695) (lf 12819308695)) (node (lf 191323345494106) (lf 1044959920468590648) (lf 191323345494106) (lf 191323345494106)) (node (lf 2089087) (lf 720660608948895770) (lf 2089087) (lf 2089087))) (node (node (lf 83573018345606) (lf 126452897726550) (lf 83573018345606) (lf 83573018345606)) (node (lf 1597507) (lf 9371972922318135263308) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 936853185493598220) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522861) (lf 140748226527264) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 139646903238768) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 9298194966416557129828) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 8191183109130111352846) (lf 8389533805) (lf 8389533805)) (node (lf 3506533) (lf 1153024871048380472) (lf 3506533) (lf 3506533)))) (node (node (node (lf 106501) (lf 136347495268359) (lf 106501) (lf 106501)) (node (lf 105015240155303) (lf 8412553062806469427246) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728659) (lf 1022413883174158368) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 720658409925640214) (lf 16712130791) (lf 16712130791))) (node (node (lf 918813498284261508) (lf 981896877879017548) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 466985) (lf 1026922976333447226) (lf 466985) (lf 466985)) (node (lf 17114587343) (lf 114361960783952) (lf 17114587343) (lf 17114587343)) (node (lf 141304359002361) (lf 1153035864151556122) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 14563942553) (lf 1035947770123173978) (lf 14563942553) (lf 14563942553)) (node (lf 8412634141899923931268) (lf 981897975981359182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 5682272792713718054926) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375425) (lf 1153024869706203172) (lf 3375425) (lf 3375425))) (node (node (lf 10847144907794660253702) (lf 95663283355692) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100344827939107644646129676) (lf 1144052852273938544) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211023) (lf 8560181040999756775438) (lf 7584211023) (lf 7584211023)) (node (lf 3408241) (lf 882808887232200764) (lf 3408241) (lf 3408241)))) (node (node (node (lf 139271) (lf 95666572017710) (lf 139271) (lf 139271)) (node (lf 7583703085) (lf 9150512897748741242926) (lf 7583703085) (lf 7583703085)) (node (lf 52232641372183) (lf 1022420480512458788) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905641238713) (lf 7969822184643240591382) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3288473613) (lf 1144026463994478597) (lf 3288473613) (lf 3288473613)) (node (lf 103916399583387) (lf 9371972912422530613306) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752388227232) (lf 738667307118788620) (lf 140752388227232) (lf 140752388227232)) (node (lf 3227913) (lf 7674674284960909033504) (lf 3227913) (lf 3227913))) (node (node (lf 12684845197) (lf 1035953267681312868) (lf 12684845197) (lf 12684845197)) (node (lf 1035941177416278150) (lf 1026940568519524438) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1117020816129425576) (lf 855768601125404686) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440975) (lf 1153043561538371622) (lf 3440975) (lf 3440975))) (node (node (lf 3825606697) (lf 1135009369000722476) (lf 3825606697) (lf 3825606697)) (node (lf 52232238784583) (lf 1022405085873045518) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129454063665) (lf 828744798566531092) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473785) (lf 1044957172092174430) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1187973) (lf 1135002772669693998) (lf 1187973) (lf 1187973)) (node (lf 12550824099) (lf 1026916380069101614) (lf 12550824099) (lf 12550824099)) (node (lf 16711884953) (lf 846773493613166640) (lf 16711884953) (lf 16711884953)) (node (lf 2072827) (lf 8191246163922941165590) (lf 2072827) (lf 2072827))) (node (node (lf 1543675923) (lf 1117005965339246597) (lf 1543675923) (lf 1543675923)) (node (lf 8389107757) (lf 981896874993303628) (lf 8389107757) (lf 8389107757)) (node (lf 130307766132933) (lf 1153011673955860492) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162391) (lf 882793494069411872) (lf 3162391) (lf 3162391))) (node (node (lf 6375530511) (lf 1117019159478976517) (lf 6375530511) (lf 6375530511)) (node (lf 15638012103) (lf 1144050653250650198) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 1153009475066789902) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359067) (lf 7674728336952530599984) (lf 3359067) (lf 3359067))) (node (node (lf 3020251147) (lf 1135020364117164076) (lf 3020251147) (lf 3020251147)) (node (lf 8781650092566125297862) (lf 124806381305876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 882802288551657492) (lf 2023669) (lf 2023669)) (node (lf 3506559) (lf 1153040265150922822) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138823) (lf 125351036813317) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 1135033558256893996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448465) (lf 1044959918186889238) (lf 14027448465) (lf 14027448465)) (node (lf 2040053) (lf 7231817313704694988822) (lf 2040053) (lf 2040053))) (node (node (lf 13624254603) (lf 1116994970222804999) (lf 13624254603) (lf 13624254603)) (node (lf 12819259543) (lf 9150503897146556252218) (lf 12819259543) (lf 12819259543)) (node (lf 52232909938767) (lf 891816086956720188) (lf 52232909938767) (lf 52232909938767)) (node (lf 1720444884832075870) (lf 7674638252865355120666) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 3825410071) (lf 136348368306262) (lf 3825410071) (lf 3825410071)) (node (lf 14161584323) (lf 1135019264605814860) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 1153035863212032012) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522863) (lf 6789194542823244169252) (lf 3522863) (lf 3522863))) (node (node (lf 92370051022980) (lf 1135043454465704056) (lf 92370051022980) (lf 92370051022980)) (node (lf 14698504387) (lf 1144039658134306916) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 1153024868229808142) (lf 7315693645) (lf 7315693645)) (node (lf 3424615) (lf 972881985465417784) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1155205) (lf 138546786959367) (lf 1155205) (lf 1155205)) (node (lf 105015105904783) (lf 9297996778346138517550) (lf 105015105904783) (lf 105015105904783)) (node (lf 16443449541) (lf 124807321747488) (lf 16443449541) (lf 16443449541)) (node (lf 2023655) (lf 6789140491931134230550) (lf 2023655) (lf 2023655))) (node (node (lf 81605370723237347941498886) (lf 1035940073541779532) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8120639513) (lf 1135009369000951866) (lf 8120639513) (lf 8120639513)) (node (lf 17248805081) (lf 1022439174492110918) (lf 17248805081) (lf 17248805081)) (node (lf 141304291885304) (lf 6936714450018637217824) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 6107127827) (lf 1117012562409111557) (lf 6107127827) (lf 6107127827)) (node (lf 47834057990211) (lf 9150611994532729618510) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500738601) (lf 6789077437138304417806) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522881) (lf 1153030367264423972) (lf 3522881) (lf 3522881))) (node (node (lf 127005338427555) (lf 95665028186156) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724033677) (lf 1022399588180606988) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 8191291195521168441358) (lf 7449927727) (lf 7449927727)) (node (lf 3506545) (lf 1153030368875036732) (lf 3506545) (lf 3506545)))) (node (node (node (lf 335877) (lf 1026916381478387758) (lf 335877) (lf 335877)) (node (lf 97318457376912) (lf 1026916379263680558) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511432038939215052822) (lf 124805576359972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956054201) (lf 855787293360226326) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5436219409) (lf 113258623844430) (lf 5436219409) (lf 5436219409)) (node (lf 9224218816401005428890) (lf 9371981919621785370682) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811075) (lf 5903633720499123699724) (lf 811075) (lf 811075)) (node (lf 3178765) (lf 1153022670414479392) (lf 3178765) (lf 3178765))) (node (node (lf 103364831690892) (lf 1117018059967332357) (lf 103364831690892) (lf 103364831690892)) (node (lf 5436416071) (lf 1135026961187029078) (lf 5436416071) (lf 5436416071)) (node (lf 1117020815994978472) (lf 8191048001141289992206) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3178833) (lf 8191183127821809025072) (lf 3178833) (lf 3178833))) (node (node (lf 11879653543) (lf 981896874993221676) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929465414) (lf 1022420479036063758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 140747823333396) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3375485) (lf 8560181070686570725444) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1253521) (lf 927843786880041018) (lf 1253521) (lf 1253521)) (node (lf 4094107685) (lf 1035923579323858990) (lf 4094107685) (lf 4094107685)) (node (lf 104576584825608357357961242) (lf 1022431476434206768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 8191291199919214952470) (lf 2072701) (lf 2072701))) (node (node (lf 1812127763) (lf 1135020364721520718) (lf 1812127763) (lf 1812127763)) (node (lf 17114325179) (lf 1117004865827684428) (lf 17114325179) (lf 17114325179)) (node (lf 128108474179749) (lf 7674638245168773726220) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522847) (lf 8191246169420499304480) (lf 3522847) (lf 3522847))) (node (node (lf 1288081172219478030) (lf 1135033558995271782) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 14564335817) (lf 9150612001129799385178) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 7305658328797149446158) (lf 1941707) (lf 1941707)) (node (lf 3490139) (lf 8191246178216592326704) (lf 3490139) (lf 3490139))) (node (node (lf 3959775267) (lf 7516897324) (lf 3959775267) (lf 3959775267)) (node (lf 8781650092566125265038) (lf 15235268628) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023651) (lf 882806686598234132) (lf 2023651) (lf 2023651)) (node (lf 119855827861509) (lf 1153043563685855302) (lf 119855827861509) (lf 119855827861509)))))) (node (node (node (node (node (lf 548869) (lf 102263641554988) (lf 140751447752784) (lf 548869)) (node (lf 12550758563) (lf 119854284357676) (lf 12550758563) (lf 12550758563)) (node (lf 44535523155985) (lf 124809468690452) (lf 44535523155985) (lf 44535523155985)) (node (lf 1728691) (lf 936856480001851412) (lf 1728691) (lf 1728691))) (node (node (lf 1646761) (lf 981886982408585274) (lf 1646761) (lf 1646761)) (node (lf 11363716799950966112292) (lf 1135002771931398190) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1126021967331868874) (lf 140752723509296) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 114852565098911132447113276) (lf 1153043560464629782) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161240211) (lf 119855693643862) (lf 14161240211) (lf 14161240211)) (node (lf 4094107681) (lf 9150566957436944203852) (lf 4094107681) (lf 4094107681)) (node (lf 9003074083391570215076) (lf 855785093665849356) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 8191291205416773091360) (lf 3309863) (lf 3309863))) (node (node (lf 1319057) (lf 136348368306288) (lf 1319057) (lf 1319057)) (node (lf 6107537483) (lf 1135026961187209306) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 855780695753490446) (lf 1958059) (lf 1958059)) (node (lf 3342685) (lf 1153040263674527792) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1335435) (lf 126452897726508) (lf 1335435) (lf 1335435)) (node (lf 11142049619144025096206) (lf 1135043453861691436) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 6107619411) (lf 846761398985261082) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 6493974572352735019030) (lf 8523817079) (lf 8523817079))) (node (node (lf 13624369291) (lf 1144016568994218042) (lf 13624369291) (lf 13624369291)) (node (lf 855785096216887446) (lf 8412643141396086767674) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8523604059) (lf 103360737542204) (lf 8523604059) (lf 8523604059)) (node (lf 141304358887615) (lf 972881983452151834) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3825475609) (lf 138547525812310) (lf 3825475609) (lf 3825475609)) (node (lf 11953940559313576148996) (lf 981897974504931406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 693632409685622798) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359035) (lf 8191147092427720228900) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 1144052852273938437) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1135033558256975974) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 7305793436785970806798) (lf 16980484325) (lf 16980484325)) (node (lf 3342697) (lf 8191246182614638837816) (lf 3342697) (lf 3342697)))) (node (node (node (lf 188423) (lf 837765192095219719) (lf 188423) (lf 188423)) (node (lf 8781505959233624260750) (lf 8486421103894734667822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16376283332) (lf 1022439171941974048) (lf 16376283332) (lf 16376283332)) (node (lf 13872496543863466033208) (lf 6936768487716607623190) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 927837190347636870) (lf 1117004866700378188) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11585104750433446281258) (lf 9150566947541339553850) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 17248755921) (lf 1022439175163199568) (lf 17248755921) (lf 17248755921)) (node (lf 3416479) (lf 7969786161343779700768) (lf 3416479) (lf 3416479))) (node (node (lf 14698111123) (lf 1135026961791287386) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848774) (lf 9371981930616901648462) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835916005) (lf 7674521152677973508110) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342661) (lf 1153018272770555942) (lf 3342661) (lf 3342661))) (node (node (lf 2751782949) (lf 927843783054671916) (lf 2751782949) (lf 2751782949)) (node (lf 1062963875027697804) (lf 1022418279878557708) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040911055) (lf 999877188910809102) (lf 16040911055) (lf 16040911055)) (node (lf 3473779) (lf 140750105575484) (lf 3473779) (lf 3473779)))) (node (node (node (lf 598041) (lf 95666438012974) (lf 598041) (lf 598041)) (node (lf 11879645328) (lf 1144009971320143918) (lf 11879645328) (lf 11879645328)) (node (lf 12691900403601495359512) (lf 846767996055027750) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9187586568371679461560) (lf 936853186164686870) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805715085) (lf 1026933973664432206) (lf 10805715085) (lf 10805715085)) (node (lf 8389107771) (lf 9372062984415078187066) (lf 8389107771) (lf 8389107771)) (node (lf 1859747) (lf 720652912367501324) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 936853186835775520) (lf 3162383) (lf 3162383))) (node (node (lf 6375612443) (lf 1135032459483644004) (lf 6375612443) (lf 6375612443)) (node (lf 7047028805) (lf 126451354222678) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 855771899660337166) (lf 892971) (lf 892971)) (node (lf 3424599) (lf 846773493143404592) (lf 3424599) (lf 3424599))) (node (node (lf 15637749925) (lf 1135019264605519916) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967751) (lf 140752723230734) (lf 131405666967751) (lf 131405666967751)) (node (lf 958515) (lf 936836688792256532) (lf 958515) (lf 958515)) (node (lf 3506557) (lf 1153043563551637572) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 155659) (lf 113258757996588) (lf 999917870841036888) (lf 155659)) (node (lf 33538393350157) (lf 1035953265466703916) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396716465226540220488) (lf 1022405086409916438) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8121131109) (lf 140751447654420) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812045835) (lf 1035930177802911802) (lf 1812045835) (lf 1812045835)) (node (lf 12819308723) (lf 9372080992216517935150) (lf 12819308723) (lf 12819308723)) (node (lf 9224371956382669815962) (lf 1022420481854636088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975676) (lf 7231844337501482516506) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5838675991) (lf 125353251864662) (lf 5838675991) (lf 5838675991)) (node (lf 175925887434784) (lf 1026932872743518284) (lf 175925887434784) (lf 175925887434784)) (node (lf 108203214782563847118798886) (lf 8191201122429109239820) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440941) (lf 1153040262600785952) (lf 3440941) (lf 3440941))) (node (node (lf 11208532131) (lf 138546787516423) (lf 11208532131) (lf 11208532131)) (node (lf 13893214411) (lf 9372081016405773746266) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023323630321834) (lf 8560081961807954444302) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391845) (lf 1153049059767681072) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 9060614188) (lf 1597603) (lf 1597603)) (node (lf 11142328842320922066958) (lf 7600896323561772761134) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6107586579) (lf 1044959918455324698) (lf 6107586579) (lf 6107586579)) (node (lf 8523800663) (lf 7231844335302459260950) (lf 8523800663) (lf 8523800663))) (node (node (lf 9887797121270329483268) (lf 112159112216652) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1107989974287171734) (lf 9298086856935755857978) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8523604047) (lf 1044938474623098940) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099733975230) (lf 8191246166121964421146) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12416393367) (lf 1026940570734198874) (lf 12416393367) (lf 12416393367)) (node (lf 15369543875) (lf 1135020364117229646) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243881) (lf 936826793187508238) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506491) (lf 8560118002699601379364) (lf 3506491) (lf 3506491))) (node (node (lf 10846892702916925472774) (lf 837765192095219756) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 51132458639373) (lf 9372081023002843512934) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 7674737325460087685134) (lf 1957999) (lf 1957999)) (node (lf 3539307) (lf 1153049060304551992) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1237127) (lf 927837189676056622) (lf 1237127) (lf 1237127)) (node (lf 3288719401) (lf 9371864819434403758126) (lf 3288719401) (lf 3288719401)) (node (lf 52232775720983) (lf 1022413883442593828) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456441) (lf 1153018271696814102) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288473615) (lf 1135019265209892940) (lf 3288473615) (lf 3288473615)) (node (lf 11585104749883086422042) (lf 1026922977138868282) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140752388292816) (lf 5903597691702104670220) (lf 140752388292816) (lf 140752388292816)) (node (lf 3383707) (lf 6936804522011184791584) (lf 3383707) (lf 3383707))) (node (node (lf 981886983751221386) (lf 1144034161046044762) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 927851487757353094) (lf 9298276019115222040654) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136904835899593) (lf 1153003977508569102) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457357) (lf 8191246172719034187814) (lf 3457357) (lf 3457357))) (node (node (lf 3288670245) (lf 1035930175722176556) (lf 3288670245) (lf 3288670245)) (node (lf 44535523139655) (lf 124804099375118) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 1153049057485979662) (lf 16040714415) (lf 16040714415)) (node (lf 3408249) (lf 999913479236993104) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1253511) (lf 1135002771930857477) (lf 1253511) (lf 1253511)) (node (lf 1532083) (lf 9298140893534214635566) (lf 1532083) (lf 1532083)) (node (lf 1777817) (lf 1022435873809694758) (lf 1777817) (lf 1777817)) (node (lf 1040507) (lf 1153029266813255702) (lf 1040507) (lf 1040507))) (node (node (lf 14027071633) (lf 1035941173053407310) (lf 14027071633) (lf 14027071633)) (node (lf 499757) (lf 9150512914241415659596) (lf 499757) (lf 499757)) (node (lf 107598678076773038304280612) (lf 7674584201973245181964) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227925) (lf 1044939577892864032) (lf 3227925) (lf 3227925))) (node (node (lf 1812127759) (lf 126451354222597) (lf 1812127759) (lf 1812127759)) (node (lf 13490512069) (lf 138546787516502) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 720654011879129102) (lf 811083) (lf 811083)) (node (lf 3211609) (lf 104465416552496) (lf 3211609) (lf 3211609))) (node (node (lf 1400875) (lf 1035941170838618156) (lf 1400875) (lf 1400875)) (node (lf 122609439694991) (lf 124805307432980) (lf 122609439694991) (lf 122609439694991)) (node (lf 811059) (lf 882795691481792532) (lf 811059) (lf 811059)) (node (lf 3408255) (lf 1153035867104346182) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 119852807585797) (lf 140753058463836) (lf 1204357)) (node (lf 90673421184014633310388236) (lf 1144039658134208556) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12396716465226540187664) (lf 1022420479572934678) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958565) (lf 5903651740395191353366) (lf 958565) (lf 958565))) (node (node (lf 9597722763) (lf 102263641997370) (lf 9597722763) (lf 9597722763)) (node (lf 16577454265) (lf 8412634134196832010298) (lf 16577454265) (lf 16577454265)) (node (lf 1567320846287716428) (lf 140752723574840) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 14093884496544902529118) (lf 8191075029336124031002) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1253401) (lf 8926396502) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 1035940071998275660) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 1153029266142167052) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359023) (lf 8560289137286418513952) (lf 3359023) (lf 3359023))) (node (node (lf 6778363941) (lf 139646433361927) (lf 6778363941) (lf 6778363941)) (node (lf 13893198019) (lf 9371981942711529554020) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 1153022669206519822) (lf 7584194637) (lf 7584194637)) (node (lf 3539301) (lf 882809992917844024) (lf 3539301) (lf 3539301)))) (node (node (node (lf 172037) (lf 136348502523948) (lf 172037) (lf 172037)) (node (lf 97318524477583) (lf 8486340039101441851438) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 1022418281220735008) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 8191075027137100775446) (lf 2040055) (lf 2040055))) (node (node (lf 1171471) (lf 1026932871938015237) (lf 1171471) (lf 1171471)) (node (lf 466969) (lf 1035930175722405946) (lf 466969) (lf 466969)) (node (lf 140202699612367) (lf 124808529952848) (lf 140202699612367) (lf 140202699612367)) (node (lf 17249067261) (lf 1153043560733065242) (lf 17249067261) (lf 17249067261))) (node (node (lf 14564139161) (lf 119854284357637) (lf 14564139161) (lf 14564139161)) (node (lf 1630279) (lf 9150566958536455831630) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 5903633721598635327502) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408193) (lf 7674728330355460833316) (lf 3408193) (lf 3408193))) (node (node (lf 10847144907794593103878) (lf 981880382318559276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 9372081032898448162936) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 1153030365788028942) (lf 7584210991) (lf 7584210991)) (node (lf 3441009) (lf 1153029269363392572) (lf 3441009) (lf 3441009)))) (node (node (node (lf 204807) (lf 981880385204600878) (lf 204807) (lf 204807)) (node (lf 7583703081) (lf 9298086850338686091310) (lf 7583703081) (lf 7583703081)) (node (lf 65426780905495) (lf 1022425978070679588) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641107641) (lf 8191183113528157863958) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5435957261) (lf 1144026464464650316) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150620029098) (lf 1035930176393625658) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140751985574048) (lf 792710503452540940) (lf 140751985574048) (lf 140751985574048)) (node (lf 3260681) (lf 828750298540867616) (lf 3260681) (lf 3260681))) (node (node (lf 12684894349) (lf 125351842578437) (lf 12684894349) (lf 12684894349)) (node (lf 1035941177349128326) (lf 1035947767908483158) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1049465172316979368) (lf 7231817309306648477710) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457359) (lf 6936804530807277813808) (lf 3457359) (lf 3457359))) (node (node (lf 7046832169) (lf 1144016568389681196) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 1022407284896333838) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 140747554865172) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3539321) (lf 140752388079710) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1253509) (lf 1144009971790233646) (lf 1253509) (lf 1253509)) (node (lf 12550824083) (lf 9150611976940543574062) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 846773495223779376) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 1153030366324899862) (lf 2089211) (lf 2089211))) (node (node (lf 1812111379) (lf 1117005966212005966) (lf 1812111379) (lf 1812111379)) (node (lf 16980091067) (lf 1026932871938097228) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132901) (lf 7674593209172499939340) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359007) (lf 8560172043696106668064) (lf 3359007) (lf 3359007))) (node (node (lf 1288081172622163990) (lf 1117019160485757030) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 14027399365) (lf 1144052852273938518) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 6493992582353198022670) (lf 1958125) (lf 1958125)) (node (lf 3391835) (lf 882802290162434096) (lf 3391835) (lf 3391835))) (node (node (lf 3154468899) (lf 1144027563506122796) (lf 3154468899) (lf 3154468899)) (node (lf 8191291231262545068174) (lf 124806918242324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007267) (lf 936845484885409812) (lf 2007267) (lf 2007267)) (node (lf 3539327) (lf 999907975236386886) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204359) (lf 125353251864620) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 1144040757645852716) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1022405086678351898) (lf 14027432137) (lf 14027432137)) (node (lf 16980549861) (lf 7305604289999667413014) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403045515) (lf 1116994971229945914) (lf 10403045515) (lf 10403045515)) (node (lf 12013854871) (lf 9298077849736501100602) (lf 12013854871) (lf 12013854871)) (node (lf 69825364451415) (lf 1022425979681292348) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529118) (lf 8560081968405024210970) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972893719) (lf 136348502523990) (lf 5972893719) (lf 5972893719)) (node (lf 13624729795) (lf 1144026463994773580) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 1153040261258608652) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309873) (lf 6936768495413189017636) (lf 3309873) (lf 3309873))) (node (node (lf 1026913085091496068) (lf 1135043454599921784) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504331) (lf 9298276031209849946212) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 936853185627815950) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 104465953423416) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1351813) (lf 138547525812268) (lf 1351813) (lf 1351813)) (node (lf 105015105872015) (lf 9371783754641110941742) (lf 105015105872015) (lf 105015105872015)) (node (lf 134154915823812) (lf 1022425977802244128) (lf 134154915823812) (lf 134154915823812)) (node (lf 2039929) (lf 6936714444521079078934) (lf 2039929) (lf 2039929))) (node (node (lf 783705509597364358) (lf 112157702848517) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16711622825) (lf 1144016568389910586) (lf 16711622825) (lf 16711622825)) (node (lf 14967054497) (lf 1044959921408114758) (lf 14967054497) (lf 14967054497)) (node (lf 3162371) (lf 6494001599448057430048) (lf 3162371) (lf 3162371))) (node (node (lf 3959644171) (lf 1117012563281772634) (lf 3959644171) (lf 3959644171)) (node (lf 56630687883331) (lf 9298185947122674466894) (lf 56630687883331) (lf 56630687883331)) (node (lf 66528037642313) (lf 6936651389728249266190) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 1153035864822644772) (lf 3547567) (lf 3547567))) (node (node (lf 15503515811) (lf 1116988373152940076) (lf 15503515811) (lf 15503515811)) (node (lf 130306155323533) (lf 1022401787203895308) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 8560226076996030562318) (lf 8523735119) (lf 8523735119)) (node (lf 3539313) (lf 8191291220809935880252) (lf 3539313) (lf 3539313)))) (node (node (node (lf 598021) (lf 1026916381612605486) (lf 598021) (lf 598021)) (node (lf 11879694504) (lf 1035923578652639278) (lf 11879694504) (lf 11879694504)) (node (lf 103367511432038389123694614) (lf 1044959919126413348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136904835801273) (lf 7305757412386998288406) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9731956877) (lf 113258758062158) (lf 9731956877) (lf 9731956877)) (node (lf 9224227823600260169882) (lf 1116994970223247418) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811043) (lf 6051252709085342334988) (lf 811043) (lf 811043)) (node (lf 3195149) (lf 855787294031314976) (lf 3195149) (lf 3195149))) (node (node (lf 12617728140) (lf 1117018060839911524) (lf 12617728140) (lf 12617728140)) (node (lf 5973286983) (lf 1144034160575987798) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 1153006176531857422) (lf 909421) (lf 909421)) (node (lf 3211601) (lf 8560118009296671146032) (lf 3211601) (lf 3211601))) (node (node (lf 12416524455) (lf 1026932871938015276) (lf 12416524455) (lf 12416524455)) (node (lf 100949364581849158054887438) (lf 1022425976594284558) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488242360368) (lf 738678302235164692) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3391869) (lf 8191291225207982391364) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1384593) (lf 102263507566650) (lf 1384593) (lf 1384593)) (node (lf 4094107669) (lf 9150620984139798331438) (lf 4094107669) (lf 4094107669)) (node (lf 104576584825608357357895706) (lf 936845487771353136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020088513050675347548) (lf 1153035863883120662) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10403111059) (lf 1135020364855738446) (lf 10403111059) (lf 10403111059)) (node (lf 140200551866543) (lf 1135019264605601868) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229124) (lf 792710506405560332) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260709) (lf 8560181050895361425440) (lf 3260709) (lf 3260709))) (node (node (lf 1318945) (lf 1144040757645852677) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 9298185953719744233562) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 7674593210272011567118) (lf 1941675) (lf 1941675)) (node (lf 3539291) (lf 1153030368069730352) (lf 3539291) (lf 3539291))) (node (node (lf 3959775243) (lf 136347495612460) (lf 3959775243) (lf 3959775243)) (node (lf 8781650092016033906830) (lf 124807857881108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023635) (lf 882808885621522452) (lf 2023635) (lf 2023635)) (node (lf 125353251864583) (lf 1153049061244076102) (lf 125353251864583) (lf 125353251864583)))))) (node (node (node (node (node (lf 90119) (lf 112155286667269) (lf 8560289163674697580624) (lf 90119)) (node (lf 12550758539) (lf 1117012562409111596) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434513) (lf 127558583386132) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056518695862450) (lf 140750642249748) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7379454317793767374980) (lf 1026922976333217797) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11363716799950966112276) (lf 1144009971320356910) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1126021967331868826) (lf 140749300523056) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224719037) (lf 1153049058022850582) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 945853788618670227) (lf 119852807929863) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4094042145) (lf 9298140910026889052236) (lf 4094042145) (lf 4094042145)) (node (lf 1892455) (lf 7674674273965792755724) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 8560226086891635212320) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 136348502524016) (lf 1335331) (lf 1335331)) (node (lf 6107553867) (lf 1144034160576168026) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 7305703364793423233038) (lf 1859787) (lf 1859787)) (node (lf 3318163) (lf 1044931877553274928) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 7516553221) (lf 1597579) (lf 1597579)) (node (lf 11142328842871013457958) (lf 1144050653250650156) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 5839151171) (lf 1022420479841370138) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 6789122477532624715798) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 927853678659469317) (lf 1155085) (lf 1155085)) (node (lf 1107989974287270054) (lf 8486430117691059191866) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825364418639) (lf 124807186972732) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358756543) (lf 140750240301082) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5972959257) (lf 139646433148933) (lf 5972959257) (lf 5972959257)) (node (lf 11953940561512800755716) (lf 1035941170838683726) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273498665) (lf 720654007852498958) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391803) (lf 8560081973902582349860) (lf 3391803) (lf 3391803))) (node (node (lf 25841275035683) (lf 1144052852743716988) (lf 25841275035683) (lf 25841275035683)) (node (lf 51132727140421) (lf 1144040757645934694) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676941) (lf 7674728318260832927758) (lf 15906676941) (lf 15906676941)) (node (lf 3359083) (lf 8191291218610912624696) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 837765197262700590) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 918829989012013102) (lf 1450033) (lf 1450033)) (node (lf 16376332484) (lf 1044959918857977888) (lf 16376332484) (lf 16376332484)) (node (lf 13872496542763149099064) (lf 855780696290361366) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1187857) (lf 1117004865827602439) (lf 1187857) (lf 1187857)) (node (lf 11585104750433446281242) (lf 9298140900131284402234) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14564335777) (lf 1044959922079203408) (lf 14564335777) (lf 14564335777)) (node (lf 3482023) (lf 8191147090228696973344) (lf 3482023) (lf 3482023))) (node (node (lf 12550627467) (lf 1135026961187028999) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768159698950) (lf 1117005965339525198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608659625) (lf 675618015605342222) (lf 128108608659625) (lf 128108608659625)) (node (lf 3162439) (lf 8560118003799113007142) (lf 3162439) (lf 3162439))) (node (node (lf 3288670247) (lf 102260353220652) (lf 3288670247) (lf 3288670247)) (node (lf 1062962225558880396) (lf 846753702403866636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 140747018567694) (lf 16040911023) (lf 16040911023)) (node (lf 3539315) (lf 1153043563014766652) (lf 3539315) (lf 3539315)))) (node (node (node (lf 598057) (lf 95665028186119) (lf 598057) (lf 598057)) (node (lf 1466419) (lf 8412697177994545545262) (lf 1466419) (lf 1466419)) (node (lf 1549304248486395928) (lf 1022425978204897318) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 9445854497302006923448) (lf 999903580947988502) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11879456909) (lf 1026933973798649934) (lf 11879456909) (lf 11879456909)) (node (lf 4094124077) (lf 9372080998813587701818) (lf 4094124077) (lf 4094124077)) (node (lf 1876069) (lf 8191075021639542636556) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 972881983854805024) (lf 3211535) (lf 3211535))) (node (node (lf 2214780943) (lf 1144039658134208517) (lf 2214780943) (lf 2214780943)) (node (lf 5973352521) (lf 1117019159478976598) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 7231844330904412749838) (lf 909411) (lf 909411)) (node (lf 3473751) (lf 8191201142220318539824) (lf 3473751) (lf 3473751))) (node (node (lf 12416589993) (lf 1144026463994478636) (lf 12416589993) (lf 12416589993)) (node (lf 114912858267791) (lf 140754333843470) (lf 114912858267791) (lf 114912858267791)) (node (lf 974947) (lf 87967104499732) (lf 974947) (lf 974947)) (node (lf 3539325) (lf 936857580318883910) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548875) (lf 5771722757) (lf 140751984623704) (lf 548875)) (node (lf 33538124849165) (lf 125351842578476) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396576851988690042896) (lf 1022407285433204758) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991349) (lf 17180622868) (lf 991349) (lf 991349))) (node (node (lf 2885787659) (lf 1035930177937129530) (lf 2885787659) (lf 2885787659)) (node (lf 12416606359) (lf 7600977394952135344186) (lf 12416606359) (lf 12416606359)) (node (lf 68725718605901) (lf 936849884207251512) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606910140) (lf 7305631313796454940698) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5838659603) (lf 125353386082390) (lf 5838659603) (lf 5838659603)) (node (lf 175925887369248) (lf 9150611993433217990732) (lf 175925887369248) (lf 175925887369248)) (node (lf 108203214782563297027211302) (lf 1153024868095590412) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 999887084515459104) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 138547525812336) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 1035953266137808996) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 1153018271159943182) (lf 1941613) (lf 1941613)) (node (lf 3424613) (lf 7674692312553558081592) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 136347495268357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155307) (lf 837765193974366254) (lf 105015240155307) (lf 105015240155307)) (node (lf 1794259) (lf 1022407286104293408) (lf 1794259) (lf 1794259)) (node (lf 7986798679) (lf 7305631311597431685142) (lf 7986798679) (lf 7986798679))) (node (node (lf 13758472331) (lf 112155958018055) (lf 13758472331) (lf 13758472331)) (node (lf 1107989973884518550) (lf 9371873833230728282170) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14967070927) (lf 140750105632828) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099197104318) (lf 1153030366593335322) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14563877015) (lf 1035947767908483077) (lf 14563877015) (lf 14563877015)) (node (lf 15369576645) (lf 1144027563506188366) (lf 15369576645) (lf 15369576645)) (node (lf 66527500755017) (lf 999877188910219278) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522875) (lf 1153022670682914852) (lf 3522875) (lf 3522875))) (node (node (lf 88859811084653856798556166) (lf 918829986595848236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 1135043453861691504) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 891790797719519246) (lf 7584211047) (lf 7584211047)) (node (lf 3285391) (lf 936853188714823740) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 927837189810274350) (lf 1368199) (lf 1368199)) (node (lf 3288719377) (lf 927837186521940014) (lf 3288719377) (lf 3288719377)) (node (lf 48934106488855) (lf 1022418281489170468) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956283625) (lf 6936804516513626652694) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5435957263) (lf 1135019264605519879) (lf 5435957263) (lf 5435957263)) (node (lf 105016045559963) (lf 9150611983537613340730) (lf 105016045559963) (lf 105016045559963)) (node (lf 122060287901856) (lf 7674485122781442850828) (lf 122060287901856) (lf 122060287901856)) (node (lf 3178761) (lf 855785095008026656) (lf 3178761) (lf 3178761))) (node (node (lf 10805797005) (lf 1144034161180262490) (lf 10805797005) (lf 10805797005)) (node (lf 8486430125394151096454) (lf 9372062995410194464846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 5903651735997144842254) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490125) (lf 8191291208715307974694) (lf 3490125) (lf 3490125))) (node (node (lf 3825541157) (lf 102262098051116) (lf 3825541157) (lf 3825541157)) (node (lf 52232238784587) (lf 1022399588314824718) (lf 52232238784587) (lf 52232238784587)) (node (lf 62129722695761) (lf 693636807732150292) (lf 62129722695761) (lf 62129722695761)) (node (lf 3424633) (lf 999917877283504216) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1384583) (lf 1135002772535476270) (lf 1384583) (lf 1384583)) (node (lf 1466531) (lf 9371927869829187059758) (lf 1466531) (lf 1466531)) (node (lf 16711885001) (lf 1044959919260631078) (lf 16711885001) (lf 16711885001)) (node (lf 1007707) (lf 7674737329858134196246) (lf 1007707) (lf 1007707))) (node (node (lf 14027202705) (lf 113258624057422) (lf 14027202705) (lf 14027202705)) (node (lf 1024061) (lf 9298086866831360507980) (lf 1024061) (lf 1024061)) (node (lf 107598382910851810972958756) (lf 738667310877016076) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277077) (lf 140750240350240) (lf 3277077) (lf 3277077))) (node (node (lf 6375563287) (lf 126452763590758) (lf 6375563287) (lf 6375563287)) (node (lf 14027399367) (lf 139646433362006) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 8191075022739054264334) (lf 811051) (lf 811051)) (node (lf 3277145) (lf 999903582692818992) (lf 3277145) (lf 3277145))) (node (node (lf 3154485291) (lf 113257214492716) (lf 3154485291) (lf 3154485291)) (node (lf 122609439662223) (lf 124805575901204) (lf 122609439662223) (lf 122609439662223)) (node (lf 679987) (lf 828759092217905172) (lf 679987) (lf 679987)) (node (lf 3441023) (lf 8191327255104513048646) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 119855693643820) (lf 1153049062854688862) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 126451354222636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396716465226405969936) (lf 1022425977131155478) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16980582645) (lf 6493947550754970746902) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403029131) (lf 1116994970222804997) (lf 10403029131) (lf 10403029131)) (node (lf 12416508055) (lf 8486421110491804434490) (lf 12416508055) (lf 12416508055)) (node (lf 191323345494092) (lf 104466221916220) (lf 191323345494092) (lf 191323345494092)) (node (lf 1720444884832141422) (lf 1153009475872096282) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1677910037) (lf 9060614230) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 9150621000632472748108) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 8191246158425383026700) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408175) (lf 1153043561135718432) (lf 3408175) (lf 3408175))) (node (node (lf 88255274378863047984037892) (lf 139647037456496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698537163) (lf 1117018059967430756) (lf 14698537163) (lf 14698537163)) (node (lf 7584194605) (lf 855787292823355406) (lf 7584194605) (lf 7584194605)) (node (lf 3359079) (lf 891817192172601400) (lf 3359079) (lf 3359079)))) (node (node (node (lf 303109) (lf 138546786959365) (lf 303109) (lf 303109)) (node (lf 105015240155279) (lf 837765195719196718) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 846764697520144416) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 8560009908611962896406) (lf 17114783975) (lf 17114783975))) (node (node (lf 3154255887) (lf 1026932874152804428) (lf 3154255887) (lf 3154255887)) (node (lf 991289) (lf 102262098280506) (lf 991289) (lf 991289)) (node (lf 139652943790286) (lf 1022431477910601798) (lf 139652943790286) (lf 139652943790286)) (node (lf 17249067257) (lf 1153049058291286042) (lf 17249067257) (lf 17249067257))) (node (node (lf 1269787) (lf 119855693824090) (lf 1269787) (lf 1269787)) (node (lf 56630151028807) (lf 9371927887421373104206) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227497) (lf 6124994650483552600078) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440961) (lf 882795693092667428) (lf 3440961) (lf 3440961))) (node (node (lf 15503532199) (lf 1026916379263352876) (lf 15503532199) (lf 15503532199)) (node (lf 112713566560397) (lf 138001326563388) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 7969930266636251168782) (lf 8523735143) (lf 8523735143)) (node (lf 3457393) (lf 7969885255928744820796) (lf 3457393) (lf 3457393)))) (node (node (node (lf 335879) (lf 981880385338818606) (lf 335879) (lf 335879)) (node (lf 7583703057) (lf 9371873826633658515502) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151174) (lf 936838889090973732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956185305) (lf 8560117995003019984918) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3288604689) (lf 1144026463994478599) (lf 3288604689) (lf 3288604689)) (node (lf 9224227824150620029082) (lf 9150620990736868098106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827491) (lf 936825693675880460) (lf 827491) (lf 827491)) (node (lf 3293449) (lf 8191183119025716002848) (lf 3293449) (lf 3293449))) (node (node (lf 10738679948) (lf 125353251962980) (lf 10738679948) (lf 10738679948)) (node (lf 1646665) (lf 119854284357718) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 7305604285601620901902) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490127) (lf 855785096081768496) (lf 3490127) (lf 3490127))) (node (node (lf 7046897705) (lf 927853678659469356) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784527) (lf 1022418280012775438) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992432) (lf 720660604922314772) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3187075) (lf 7674737355146901635140) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384581) (lf 1144009971924451374) (lf 1384581) (lf 1384581)) (node (lf 4094107699) (lf 9298185929530488422446) (lf 4094107699) (lf 4094107699)) (node (lf 52233044189211) (lf 1022425978875985968) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056411) (lf 7969930271034297679894) (lf 2056411) (lf 2056411))) (node (node (lf 3422724115) (lf 1117005966346223694) (lf 3422724115) (lf 3422724115)) (node (lf 16912982202) (lf 1035940071327055948) (lf 16912982202) (lf 16912982202)) (node (lf 134705812644037) (lf 6789194529629104635916) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408159) (lf 7674737335355692335136) (lf 3408159) (lf 3408159))) (node (node (lf 1288081172622163982) (lf 1135033558256893957) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 14564270277) (lf 8486529214475047567450) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 7674584203072756809742) (lf 1941731) (lf 1941731)) (node (lf 3440987) (lf 1153029268558086192) (lf 3440987) (lf 3440987))) (node (node (lf 3959808043) (lf 119852807929900) (lf 3959808043) (lf 3959808043)) (node (lf 8781587041621250719886) (lf 103360737280020) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 999895880608120852) (lf 2007251) (lf 2007251)) (node (lf 113258757996549) (lf 140750776664134) (lf 113258757996549) (lf 113258757996549))))) (node (node (node (node (lf 1335431) (lf 125351036813319) (lf 1335431) (lf 1335431)) (node (lf 26941189349415) (lf 136347495825452) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432081) (lf 1022407285701640218) (lf 14027432081) (lf 14027432081)) (node (lf 2072821) (lf 7674539171474529533974) (lf 2072821) (lf 2072821))) (node (node (lf 11476787339) (lf 1135009369000722437) (lf 11476787339) (lf 11476787339)) (node (lf 12819161239) (lf 9371864826031473524794) (lf 12819161239) (lf 12819161239)) (node (lf 6376087639) (lf 936852083230507068) (lf 6376087639) (lf 6376087639)) (node (lf 141304358953199) (lf 1153018271965249562) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2214797333) (lf 138546787303429) (lf 2214797333) (lf 2214797333)) (node (lf 14161600707) (lf 9298276018015710412876) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 140746884349964) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 855780697229885476) (lf 3375413) (lf 3375413))) (node (node (lf 1026913085091496068) (lf 1144050653250650117) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8043708269824413548682) (lf 9372063007504822370404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389501005) (lf 972881982646845454) (lf 8389501005) (lf 8389501005)) (node (lf 3506535) (lf 999903583229689912) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1613957) (lf 139646432804869) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651750) (lf 7600977388355065577518) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14497235140) (lf 1022431475360464928) (lf 14497235140) (lf 14497235140)) (node (lf 66527500640313) (lf 8191102048734865047574) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 927820697673220230) (lf 112159112429644) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16711622809) (lf 8412697184591615311930) (lf 16711622809) (lf 16711622809)) (node (lf 17248805073) (lf 140752723689542) (lf 17248805073) (lf 17248805073)) (node (lf 3195139) (lf 6936768493214165762080) (lf 3195139) (lf 3195139))) (node (node (lf 6107127819) (lf 1117012562409111559) (lf 6107127819) (lf 6107127819)) (node (lf 56630687948871) (lf 9371972923417646891086) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 855766402102116366) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195205) (lf 1153043561404153892) (lf 3195205) (lf 3195205))) (node (node (lf 15503581351) (lf 1135002771930857516) (lf 15503581351) (lf 15503581351)) (node (lf 130305886822541) (lf 1022405085738827788) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 1153035863346249742) (lf 8523735087) (lf 8523735087)) (node (lf 3359091) (lf 1153035866433257532) (lf 3359091) (lf 3359091)))) (node (node (node (lf 335889) (lf 1035923578652311557) (lf 335889) (lf 335889)) (node (lf 97318457376912) (lf 95665028513838) (lf 97318457376912) (lf 97318457376912)) (node (lf 1777753) (lf 140752723410980) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 7969840199041750106134) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10805715087) (lf 981897977390645326) (lf 10805715087) (lf 10805715087)) (node (lf 1548349) (lf 1135009369001164858) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 6789122472035066576908) (lf 1876195) (lf 1876195)) (node (lf 3244301) (lf 7674692299359418548256) (lf 3244301) (lf 3244301))) (node (node (lf 12617777292) (lf 1117018060974129252) (lf 12617777292) (lf 12617777292)) (node (lf 7047028807) (lf 1035953265466703958) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 6493974567954688507918) (lf 893027) (lf 893027)) (node (lf 3244369) (lf 1153022671488221232) (lf 3244369) (lf 3244369))) (node (node (lf 15637749927) (lf 1035940071326973996) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465358) (lf 936826794463068174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312604388730732592) (lf 792721498568917012) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3416479) (lf 8560226106682844512324) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646737) (lf 102263641784378) (lf 1646737) (lf 1646737)) (node (lf 3825508373) (lf 9298194936729743179822) (lf 3825508373) (lf 3825508373)) (node (lf 104576584816600607743361050) (lf 96763667775536) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050675347516) (lf 999881586957320214) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013723795) (lf 1144027563506122757) (lf 12013723795) (lf 12013723795)) (node (lf 17114325167) (lf 1144026463994560588) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229092) (lf 8191147079233580695564) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 1153030366995988512) (lf 3162407) (lf 3162407))) (node (node (lf 270361) (lf 1144040758115811430) (lf 270361) (lf 270361)) (node (lf 15638143177) (lf 9371972930014716657754) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 8191102044336818536462) (lf 1958115) (lf 1958115)) (node (lf 3195229) (lf 936845485690978352) (lf 3195229) (lf 3195229))) (node (node (lf 11745452195) (lf 138546787303468) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 114355853721620) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 140750105313300) (lf 2023603) (lf 2023603)) (node (lf 126452897726469) (lf 8191327260602071187536) (lf 126452897726469) (lf 126452897726469)))))))
set_option maxRecDepth 524288 in
private def p27789 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10fa8b2d02d06191a063358680a08b07dc822507f84920654794447b884a127423d47e98cfe41fc3f447558f721d528b1c49d0d29435686a8724a2c31f9c8afc73b061542fe33590bf0cfd45760a68156a2af06548ab515b84d20a128acc60508891e4614287910f721c8a8abc61509ae167412481ef05da13b410991558f1e1f443865153a0fa1caa8a8c36722651c563f58714a29f07146375133a26601a28a6c069226602b28a5d05d0e6545262178444a28f11ac32f479b8c6a197a3a9c79b0fa21d4a8a2c26d054d450e039807704b545063dc8790a27f16dc28546d38f921b4c0344415882a448e8918068a27b1e3c3e887e0a27704b4043423384660702895d12b2252198a379c7d70de544e62398086a25304c489447c18fbe1f042f8513787aa113c46e46d58daa01a23b6c76d0dd71f64375513586c6119a899c6dd0da144c6026804f055d44be30a87c38fa21f0c2f846e58fae1b923b3c62f08ae1d9c285512d8eba1b763ec86dca25704cc894c0eb010d449e07680868dab1b5408487af0ddd4496233907780d241dc3b751238da61f243af512192d225ac043511f81c6021a88ed02d0615446e09a8086a23307c417582c8a22f046c0948458a04f19cc81351138592444c2405115863e0d32223c2af054e03f40968112887f10fc2fb8446a17719d42e590baa2271cbc39e877ca22319d431b85c30d55421e33b9086a21f19cc84347658fa21d923d4c5b3080615cc3d483da8eaf1e243ab510d9fca13a479f510b8b62127431690b2a1c71cf4397479d8f721e722bcc5790aea438a884c24904511fa63f487250d2f19b434b85eb0589441e2bd857921b9441682e87daa2071fac3929030a113136484451018c5616dc34a50ff81c202fa87ec33f0a1543ee29185d6a1f3406487bc1e7058143d617890f384920c3a878c67b0d261aea877c38d078143b61bc8086a0470e4481150af8cf2408416d902504e609d485750eb85ea19e42d49026a1d341dc03450218cf2162c10282072041439e0f285588f531ea43ef8750a1cb109422c50e38c721aa2870c67905fa1aba366c6cd0e11437e2d886948f571eac2b950dd885e121286dc33f1b614366335862d0d311f7633c814b0912121c2c5860505b91b1636287dca1af100c2ed50998cde0e142cf9098a1ab1b343ed867ea1a70cc41e050c1a1821d92868c5f90c0a1102867c67b0d751dce3f58772a19b0bd433c90cb8c3e1a3234dc5bd0d35432618790c78fba1f7c39a50c58c3e1102861c431086600ba130d07f0e290976130807d04b943063e887ee87330e641ca802ea17f1c6c85ec66d0c5616dc34b450f89b2143a85dc2fd0d5542e617f86aaa16f077c0ec84fea16b138427281c0a16740ec34a47a78d9a1e9c2b9477b8ae61f6c3f587a68d931b243bd50578b3e123c250866d216619f43ed86cd0ee61fa482b50b389420e1c2de866d0bc2178c34a905b08f142c63ef8774a15f0e741cd802ea15b0e4c1c7802ea0b7416c3ba50ab8b2e1fa436687b12153094c2eb50a7a11a1fba852c66d0d35428e27184e5005d428631684a70d291d363dc874ca13f175c84ec7dd0fbe1eca84dd02b0f6142663f686c50eea1fa436687db091e19f42f18478a12f16c484ac66d0d2d424e12985daa123137c30e85a509fd423e10082428e3741fc3f446cb8d961c6a363c66d0d8d42363e8879aa11707bc1258226a07340e42b95089867e143a3b3c79d0f721d9a363c1ef0d8d1a7634e907b044d1c662b987790f721eaa363c69d0fe21b1c38c8249044d1a563368694a10f187c34550858ee61fac3a55083818a030c04e80df01c23b0472381611d3142063b9907f8fd61f6a83ec7b90e3141ee38c87b90fe141e606280c3004601ec08950778f5e1b5283ac2710c0e0404154501f862e0d3a0cec03d03b20672785c63b203d3c0683a8f0b06d23c0283ac36b06ce3c1a28ac4e10a2a16320cec18d033941ce028831d071a0d3277ad0731dea0d8478343eb87d60c741a6507386d20d94778501da03a41c41a9835107c60c5c1e0507186da0dbc1e0501d87d64072000c00f00020c8a837c04f03ba021a6f1c1531bc541b60288373010d41ae78c85d31e111d1e3eb8746883b10740435069817205da833c37d010d41963ed86cd0e4a1efc162856f0be1157e2af85650be20b143e187d10e51418e23584d0a0c310bc828c677095e414282fc5cd07f941763f58724a0b71b143f6504389ae18542ce904289fb137c27e50598cee0e4424550578cda16f41c386950bd211e282ac7f5061e1cee365873aa0a705041665051872e1212827c4df06621412826c6130b420bcc33f50478cf209b416a47278cda411c36687db20821c9c36287ed0d321a6c2f0855d0cfd410616385e52081412e3f690498fbe1c9a823c66d0e4a1fa416385eb0d31411613482c4a087065427850418592159433f503f86f2156281ec66d0ee61dd436686c50fb61fb433e855d0d2940ee2b987ed20731f7c3d450378c16167c33f50358c5240ce30782b70c8940c63378141059140be12485bf06161a5c816c73320571fac3f450298b420bc434150278c3e1a42812c48b0c0a0b6a811c42f091540862458435086e00ba80fc4e10b8e06fc28f501d863a0d5280dc6390d61406603d808104c9154e0fb81f1137915462a880850aa5) (q (ReplayFast.packedGroup 6 0x47e610291f7840e430a8fac39121b944662a29118a3e718dc2e186a8a3e31684178867ea07b40f423c85630ad219f438d8694a3df412c34c51ed8a420cd428b51b18722169c19891b109720f028f5c45f0c8147a6217843ca3cf1c6c33f51e581c6090a8f1c5ab0b19478613482e923b5477e18b834ca3bb058422c51db8cfe441416351d98b8618dc28f851703be156a8ebc3330879475607e8112a3a71cf419351d1a16211e28e7c3230e8a01a28e6c7eb0c823c363c487ca9dff3c3477f844f1c711f0633682690d2a1f043f651ab8b4a46aa8e5c09d0179472636287cca38f02e46d851c58c2e46328e1c1eb0aa9470630685250c8546fe0ca8f3ca37b07ac2ac479f8c36197a3b4c387084a1e643cf90b10eae1da424083e102da11728ddc6d10e0a06b28dcc20105a911f6840847ca36f1cbc8c451b5813a031288cc5a7223142068408684a3670e5c86e51b1885e0cc421e51af82221bcc36051ad8c4213f28d5c61d09f946a620c91a7871a434e2d390d2a1ff027487f51a5813a02fa8d1c419071a0fca8d0c5cb233f18c4354519d872212128cdc5cb0d5d46662cf867ca253169c89451978b52443a8cac5a5221d464e30591918b3e123c8c290810cf9463e2d4868ea31b16a43455185884a123c8c1c38508f145e62e484b30d5145be2d483c4a29b07840d1513f83d21552894c62122330cc427e511383ee0b32885c1671dfd43f631890b98b921aa2845c76508ad41e607080c29fe707bc3d543f58b060fd27a8cf510a123fca829c31706a14116086810f0d7a1b02820c61522dd40be0249184a05300cc8a650258ce2444a80ec66d22151ea61c187a88d3b19b434e47678096460a2b0c4d90ecd111e89884468abf15842af4e018cd641026f1c66d205d1fae31790fc8d8f16fc36347df80a240723ecc67920491f5e33890528fa313648bc47cf8cee38023e4c67521711f1e33890448f8b136489f4233809e08ca3dfc1e7225111ee336847a8f7319c488c47b78cd640a23d7c5b521151eb602690788f43053c6f1479781ce0992164c671059113ae26b84ea8a1713642854197806e065a191c03906450c9601c8324815300cc05440ab806602aa056c0330159044602281108177010c05d41af808e06ba0d8c047036106b602381ac836b011c0da432780720c9a0d9c0470365042601a8108868701241a1434180920d021a3c049068d0d1602483448d3319b434c450d89b21432385c7df0e151e363ef878c8daf1fac36b47898fd61e5a37ac7eb0de900463d780108e871ebc3a146fd8f5e1bf2370c7af0dc11d863d787608e831f243d0473d8f921d02381c7c90e051bb63e486ec8e271cf438946fb8e7a1bea3b4c7890ed11d3e3c4874e8df31e2437c47ab8f721eaa3d2c7b90f6d1e3e3e887ce8e431f4439047858fa21e3a398c7310f091d1639887448f471cc43d247718e621dc23b1c7310ec51d2639887488f0f1e1c3d1471d8f0e1c72382c7870e091afe3ec86be8eff1f643bf473f8fb21cfa35ec7d70d791bfe3eb86fe8be31f1c2f846d98f8a17c236bc7bf0be115ce3d6857280d31b6403446d18dae01a2367c6d100d11b06367806880231b0400846c38d86004235fc6bf00211cbe397873d23171fd434a5189894a050416385ef0cda0b242b885eb0ad61a548c3c7ed0eeb1f7c3ba84808d3719b434d42c58ce20b12166c67105990b1e33882c6859719c4165467d8cd619f2342c66b0d091a0e3358682a06f19ac81b447d8cde11f2240c66f090111e6337847888ff19bc23f44ed89ae13b2277c4d709dd13c626b84f0a2ef012c8bb50ff809643fa88ac051222943862e590e0a19719cc86550b789be42da80fc051203d42862de90a087d701441f541c1809e07021a8c05106a10d560288354869f01441a7434d80a20d321a9c05106a51ab633a86ac8d5719d435546af8cea1aba354c6750d511ac633a86b0a03719d480d44898cee1222243c677090d0b7633c82dc891b19dc24644858cee1212245c6770915437633b90dc8d1b19cc346419189ca0642060c04b0181031602580c48a3f138428f4113809a044a061c04b018502f602580bc817f012c05f40b3807602ca27fc4df09fd140e26f85028a3b138428e451b89c2146a28cc4e10a31145e2708516833700f40cd41a3807a068a0cfc03d033d068601e81a0866700fc19942d58cf20b5216bc67905ad0b6633c82d885b719e416d504d8cd64132280c4df0a01141626f85048d2319cc348468f8ce61a3a345c6730d150afe33582bea04719dc81150b5809e42d2679c20d041233ca35ec6bd002146161ad8414a30702f404f80a1814216328c0cdcd02c63ada8bfd17f04a2094c4df517f950a0924510517d9dc63e4c1848f68a2f7057c0ac8097016545e62db850ca2ef028405f517584020be41215173895a12ac59646698b3a065410942bf8cde19b45c642bd857e0af2333c6670be619a289cc4712271380630d842f0c0d0af615e80869a5734ac70183d51c0145c67058d2f07aa3822746cda11f9a0f547e54e2d9ace38b40b68e8c9d273a4c719816d1ad911be30d846f0cbd435633590d48fd340ac3c547258cd61fa2366c6cd0e4945be26b878b0e3e13b41428521056219828b6c6110b3219fe335867ea2d71c8c387c7b90e1d45a67998dff04fe3e4a8b3c03f08d6) (ReplayFast.packedGroup 6 0x1424368870503614dc607a876d824604243b68462a6df0404089536d87de0d329b5c3ef23494da61b683ef23bd419e07790669a1700e41b190e8991b34141828d0a989f02748514c4b9896313c646828117e94d9e0658be0a29f174c61f4b178a462c5a62ec30517e93016602914f18b94d963778108a6c7037404a80bca6c3137c272928098a7036c0668be09897312c5fc827b17dd312e13e827f18a530160e881cb18952d062bf858707e62d04602535f812a0302637d35d1902071c637535d83aa072c630535b86e24d325a0c4e1180e30045f98bf10ba62ff41e9850916814d6603e807b05814d5e04180850581498e2c892628e3f417438f53559846307c13f8bea982f01240228c16a6a707940cf535187d24a2a9a7c4df09c2470c89f93448f0f1e1c368534d89c2138c1a8534b86ea0cca9a4cc93061232029a3cc35185e09fc5f65345989232541848c84a687020c0408554a6831874348414582920514017533f8b62189484a533d808a4cf46a65077a0ee118a99ec0471b020a7c6d1418d831a066a99dc273040a0b52975c50503ca13f2798c60d25d534366868f3104163d9a325c64b0ca2181a99cc0df23954cde2128480a41f483c3f7533585f6406a970d2e10f954cce0f181a2a6630c14322532f89021b243f990a0a10346142479080a65b479c34a47eb89b21faa995c12b02254ca68f8909d21514c9e33e91c90c814c9631c9234a39b16cc26c852923994c8e3f187a50ba9458e3169162a64318d491a531f8a66190298ec71b0d3548d633c9234a6371fbc3c78640a09f188482752ed8b3a0adc0ca92eca633148c2d790a8a5d34ba432053178c823c342855315a12a15ac16253138c864c463c787b4a61f094c109515b856e456a854c59721514c363d387088db31eac36c530ba4d64252984c4b323e54c1e25886a8a60b07940d153038bfa10c432f930186f20cca97fc5b1250d4bf619f90a1094e1fc43aa83daa5f7050492952f9a2960c2a97bc25306154bd60f882c4a5e7148489452f18d6a443a968c2531ee1498e2d886250a66498c84a51f78c0a4b448fb82daa1df106487752e5a5ca1fc23c6c78d0f6549e693c87eea5df14cc976c4ed25d2190a975c53309d54ba63c687cca5cf1c4c3de52e58f4a175a971c5fd0cc94b868158694a5bf184c174867ea5bb426c34a52db8296408a96cc3310889498e84d85d4a0e70d441a6907324c54b5e08080ff0c0d4b562e3823ea58f4b1c36052d3825e044a1e4c555242e156a1e1c3c90af60f0a968c273040a0b6a967c359062a04249598322a59b14240d752cb81b21d7c20783cb25154b263a48706a58f1bfc0d6821d01794b1601980d50d810ee627983b906654aa60688033008a03cc36a50ed8262037c87643fb86fe4aa21fac3f507f51c762e186b084b31b4438e8258a5871f24131501186461d143714f519ea24042928c08124a14b063e4825ca57f3efc1818fa8a57b1b7c05552bb8be617f422052b98c721aa295bc5750b060f1295ac63921714ace3a286f0a563048c94652af8c721ab2956d05d25571ccc18652a98cba156284fc593213d4a9e1af86d2a54b021413152a38b26184c177867ea54318ec2e381bf0a310ab63d28738854b0ab42ff82a4a53f07ac1bf865d0ab54a7621c843b0c0d49f606e927ca537040c30352998b8a18ec28c529781e6042294ac4f9033d4a4e14c828f0c0d4a4692a8108a51f0f9c1a645478a8e414a946c0f502110f8e1f1834ca517025406e80be8d2f40ac82e8696a5131cd4399904920561a5a943c6710bce1eac39587f10d2d179e2f385ed250b4254941d04b05894a060f0819ea13f427c33e50ed807e43b220ac36701b2105293fc2ed05c2274a93ec095016549ee0e381b0a4f31e3c3215277893a031236bc6d70f951c2e385830aa27b44f427552758bd60b12939c0cd01963b0a6f6c0d9019e357a209c035007200dc6f6440d881a018420952718c76147a937c62b217a429c3e2526d83ee08a2829c36d20a549ae3c787eea4d308dc070825aa4cf0cd422e524f84da493a932c0df0185498e2e2858c9acb05b46b252618e420a1a385c70b0e69497e13682a8a4bb0744874525b85fa080485d85ff05b9496613682fb247248ea92bc26d05f60b5a92ac6e10ddd494e13482e1058d494603d8262a49f0be4926c20105b9119687484648edf189434c44658ede1192925c6170cbd49263168698a48f06fc15752458b3e1a0a921c1ef241949063f987e5214a1a642ae85e10cf948fe0a09236a47b07dc818523b8c720bec35552398b0a0b7291bc2e51c0148d613686068d3b16fc34e523383da0b6a918c1950c2a13b2917c571059948b617487c6a45716fc85247c98c72172c3e452298c4e1f0a913c1f70fad48960ca8284a42b167c90a52238b32168450751478c62451a910c5cb05fa1ac290fc6c50d0948761c385c107c1486e3658572a43318c435652178c66147a840c59f210148562d089e09fe717047f952138a421462908c387070a2baa907c78f0c89483605c85c10451482e1c380b90b820f7a904c1770df61df2903c52109fd4816220843f0c420cca901c57109014806194843ca3ff12b434d51fd829642ba82cc14b20b147ee17181f10591448e2e6858ca07b1e3c3944411a2461042062c6250c1640f204fc09f0189))) (q (q (ReplayFast.packedGroup 6 0x65429992ef09da17ac3c854758806175297cc2e325f24f9aa39c56d0f8551c62da907d0f4a1ebc90990a8a8df41f43d282270bae484e0d29212a8db170c31b8518a8d71724a2754698ce21ddc3be87c321c615bc16652cb8da64b2a3b4c33f0ed21faaa33c4b326f5519678a8d7102e638daa27c38d289d518ea258321078551862e582ff20350e8e1d185daa8bf05ac6c24b118b2a1644588545d88320e341e2545b80560532a2cc0e7016538a62d187aa9ac7358c71481731dc1515e1838d3c9adb35b471981731e1d36661828d3d9b3239840b58d3c9b3305a40b38d98a7db34ec76b8e2702e6358269dd3ed1caa05ac69d4de99ba237a40b98d26a8ab05847285453870e120286bc5b321ad514629485d6a89f10641fc4ba9975e2e642928ba4877f14cc5d443b7876e0efc2c6524d85fa4932a26c7a50bb54bbe2c892eea89716442998f310f1a175aa24c5750b060f02a23c5a921dd4f1e9e382daa88b16d42eb51b985f246e2a1fc0690ec6103a923d247287e288a3c3c3690f0d4eee17693baa88707740e054178b22148c98c878d24614b560df92d4a48f094c1248a869f5718ec9234fa3a82e1212729cfab1ca6114c7d1544197162d3c24d8b72a87f09444e0543d804e02faa1dc55909fd50e6975855909f950dea15808506f250d60cd84fea867411c2c2901aa863189c2d785290a1a3c34321542f8b2e085a85bc5b9067e1da4287503fa16e13fc81f8504a6234c44320542d81c20992a15c50525d6066aa14c4ab21b1509e2528698a84b129485251d1a2c6109424e91d10fd9508e3d387b0a84304b4089541f8a42175aa0ec25125c9486e2e0824903de486a88ac5332719122e0ff81b903210fae9508f0b06e644541f5848aa71b16d49c64437886a05142438489086e506e1ce802ea83306f40c84435886a0e6c24254178c021632a0ac17d099d107620f841ca8274b9431283032821486e1c3921b24195046299940fa4f24cfa972c5b10b224cfc29992e4a81b0b840ca93e70e3e456a366c2e10b22501436693e6a8170bb4124940983de19a29f4d23b0b0a4fa2a03c6b70c621aaaa02c19503e24c3a9f2c7db0ad64f92a01c4a50282429434c856b0ad217a481254019e164a849ffc373069943ee12890faa7fb413438d922aa7f709b416d447d870a123c23e530d849607bc9868216a6274c4c2eb53f9a4d64cfa9fbc6690e261f9a8f3d1e7212948b696f910524594f9e13492f585ce4bd2822c04520894e161ac9384a6e7072c9b9530388724c0a8e6c62f23994bb630a92ec882b049c20a476989461da23d4c5950f51420e0259082a7ab0b849f353d18b264f529c6c59327a108e617182389fff18947ff52fd81a24e32954c1192551179e2de92fc87f707ac1fd45678ace179a8dbc4a5236d0c8e1b58322a24f0134893538386da4e0a9fac11f021143b60f590eca59b072c96651c18c4e47028a3c6b7228d078607381e087730df41dc434f86e60d3a94ac1e525293cc62c88f308fd716e43f55273819e49ca6f6c0db1bd948562c99214a233186488c52238b26488a3e8c62b0fa11f1631587c48467076c11953f383ce1e5a9edc0dd27b5471635c91c4a67b010c99e535f81ba4d7a38ec6370e394fc62d49026a3bf0db48ef501f86da407a9f7c2e104a24f9a9f6c16702d2364a9f5c2ef04a2458495153e985f6411a8adc60f22b54f9e97c9378a417128c90553e5a0ba0b129f1d05b0d294f862ae85652509446e0f3911aa7bf171c28d41e183c209929eec6210a054f6e04a928b0b9a02f29ecc0e307d246929d3c57b07f1419e2e683f68a2304a4369432382524e9a005c0390e7a1b4c005832287cb47642a840a583d2419a051c0a5014616321a7c51107ca0d3a04cc0990165449e0959126a7af0bbc15b916d23924702851c1470286428a9eac25323e24f4e84e85daa7a309442eb4b378bee17f43314b2f966e2cbc2518b5c966f12a424f8b36a79f19d42e586a90bf616329e6c5b504514f2e26c85af0f4d4f262a292a0a68316949a053c78afa1a429e2c7f5214937066e0844f1b6146e613691b8a787037c8d253c1817236fa9dfc59325bd3ffe305932c9fdf37047ff83d51fdd4ef62ba86b0a777065478e53b9867e14942b05297822e4a5a9dbc6dd27454ed630d92d68f0f1e1c2a0529b869a07641a84105820a4a6a9d9c3ab275f022c9d753b18aa2413e2d3904ea75f032405553ad831206b29d5c03906c243a29d4c371010d4e9e31f8466a51f0dbc94753a587de4a2a808c3a920224e921f1c36f07c54e3e09a938ea74b03541d480aaa747023405553a183d6021a9cfc42f09154e762bd83fca7370e84059429b85360a84303539986e20d329cbc295051a181a9cac1e520d94e3636e873f27194e4e2178486a7231724357538f83d60b029c6c3ad0646003c05552a780924a9a9c5c015003a021a9c4c0130036021a9c3c3ad01550c6618c8332a70b012418a91cea273106c89c5383862e414c1a681d98b8a146204dc11f2519026604c809b0b1900263698009021106360ec818c8dab00d436a5381806a048c1b386d4a6ff04bc8ea537d80760394043537b8b921ac29bcc2e10f8d4dde305867e847307c434b4231846208e42c6537581ea4b3a10dc0810106144c2ac42118422159410d44f989f206729b9c04706be) (ReplayFast.packedGroup 6 0x222e8308ab5093e2b020dac6932ae62b64446888b111e55f4560843520c24e4c55384ad0b7a3f5485283010fde1fcc10e878f0df210dc0c381b91ea606d438086eb2b02418c2688f17156a0d5456b845f02fe06043168ffb0c164dcc3205581826e05f40ba92971c2155fe6e581671d0955f6ab98ad92af72b542d894252af31fb436292a2aae7443c8ca85752af2441c56095732afa55ec56d557d958246545658ad50d522ad4318957caae72b2c56a85b10b662b6c5539573156a55f656b8551093e14cc80b557995aa55f4abc85b10b662b6c2598aa6aafb2ad44e69195159618a43168ad715b6451c3e4852122ae28d2abcd1951596135c88789cd0b1e55e456d950b09662b04553866f0f92486c51a5579aaf212bc560957b939a465456590cb05be2b5430f8253284a4b943f887f515ae1e9439d846b21520c2cab6c5212ad955e624c89cd232e2a5c56a8aa70d2a426cab85577856e183c32155758d724652883d107221d55ce31886b3217155c612990d6aadf18b486f556d856255ae31a8664aad30bc44e655678d8a55968f889ccaac7126c8c855618c6a198aaafc49d232155763128694aab7188427f555984a20c3aaabc5210a6644a456552f18d6a1aa42ba92f08f6f1edc4e65555a4d6458aaa9c5bd22021fc43aa83e0aaa3185c34554cf86ee00fc02580e122351f66a6787d8aa9f127c8c851238402448aa6ec6c929b95536198843ea103126c840554b826e055aaa4c43f08620ccaaa3c0f30da954de1c287aaa8f719dca3d51b18c4246c2a7bc62b29ed2c462c98b10a83309bca0c52318b3a48c2876c04b21d9451e30d9146aa171ad4a8547d985ea052c16d85f92a6e1f62963c047258d551608f86d4aa870b7c9f8550b8962550c345950b0be6160c9835543896215d42bd93070bfa1212a62c637298955063bb877d0f86438c2b782caaa7f0ffc1e2519d89624672a9ec0b91b8d54ee35a9194aa731694a5c55378af61a4236bc4d70dae4c7aa9ac1f70589435e2ca90d6aa6743742bd9026aa630b84142552f862e0cca917d049216248baa96c5b10ba954ae2ca89e4a3d747ac21e54a58baa52941d85529888211142348332a45f48bc240549d8b3e52728d8d1b123e9549e1998444aa4b160c1e355238ce207c42cb87aaaa433cc498f832108be10f298fc60d263d547e3c794d2aa3b0ddc222551b86421112a01d1892096500aa8cc4ab16b5545e87187f50e5a1b24212849d0d2a54562b48480aa27162c12052438a521faa856c5bd09421a521c9c24b248502be057839307890cae2d390ad005e0cac1e0551181724872a87d3e123cd08560f7824b0429542ea85868a8e33164c33e45bb89b216ec38c543987820df4a1c5261a4c21f82a86d4ff267d542e2fb8484a3db0e0c2ea91ed07b54ba629992e91e6138a61c18e28aa1314a428555078c4a437a82dd05b22c554162d89162a2ab455433454b18c7652c28eec4ab23b94a162df81f7250913b612585d684f313b413c8642aa0741743c55469828219c491394692a031ca4a398480a9ff1fb482493e6a9fb17041c187a6a9370e1ca4d508ba1161fba246c60529020e6c246541b886a506c2425315a056417498a54fb8fda1b14826414982920e7424654f98b7a12b434a54f78b6e143aa7ad1b926760702a1dc15902be025c0a65437833650dca1d54f381be02faa40c26f290153c67e18fc90c7e3e4aa77c2390e1153b615b86251bc553ae83e920ca9d340ac38454e78c4a5362a72c5bd07064a1aa71c2b725f1538625a937aa9bf3b0472381671b0953763f29198a9b7092492147758fda04dc3ba45f18cda17c2849c597212553662df9094a9af40ac99f54d58296493a6f1c2ed1bc51c2e176940b04921c2aa69c72929a517c62b385f10f86438ca69c7ef2629159e2b78566a9a3168417891e6a54b01fc95254cf82964082130c26123e153367e38d9b02e6398aa65c3870282128c81254c9941e149450b54c785ea46e23c8c2b70f2153162e18516a6230944a2252ad85c20adc95693788f7b16bc294862726211c563d987b10f7a412438a94c38e765252a60c61d297f169428254bb84a252eaa5ec2b727dd52ee2da85daa97300fc01e85048f230bb43c852ef8b4247c412481ef25de1f8a914c4d9245152de376875ea96b44149f354afa0ba52baa59c36b08c952c62e2851687d750041f58434a95f15bc2f682c4a95b44b405554ab8c3250aa971c5f725c552a61b486d2a94f40648ea54a58a420c8427e54a386d2103aa50c6330a2d527e2fc85ff0cc952761c187aaa93717043d554998a424a82a4bc04f00a2147aa4ac2510b6a521c9368163061d51462d79450a92728141248a68a5ef04dc927512da25a103a286c5af0a52189c28650c7a3e2431c97b5491826e05ea774c3091dd1523e29486270c8514062d38500a82b0ffca0a548d856e4faa91cc26d05f648e499a52f785e24bdaa19c2fb2865522e29086648d871c14361448b84de122aa44c397095e1222a43c1f7059113ae2ce91410e1e13ac10b94858642029c1e144eb8b3a13aaa41c4d90b721eaaa40c271005d456e0f882e1042645ac8ad5311a62242a27d1d3830a3907fe2e68397095e10dc0ff8fa2a8ff18ec28e547d8b6651d2a3dc5cd072e1632a3cc2e122b551de1488242a5df1c3c10b47918b2e)) (q (ReplayFast.packedGroup 6 0x1aac5d88983095e2d1c5b58987130a1f6456e949b143d38063558bb1130612bc5a385bd16d618b450f861329a12e8e179932c93074e4c09b86ab02962b745b58bb1095618b434c87ed209247ec50f46ab89621aac9c981372a162ebc1c88b190b3e160c25886390d620bbc309867f0fb6417492982fb15b91ab631c93068d5712c486e433b8952471a127c6a70d6a2ebc1278b8323ea2c642cf922c849f0b940fb923d21c61f9c8b69439172e123c58c91a9168e2dac21294ca83f318e4349898328ce420c5a387790efa2dac83e87550f3a1bec3558e0115ba09b492b81a521122e8c0df871d1506126425885c1170602e4905822b243a08b4127824d06b60cec0f681f903ea4114a4882dc8d571a4c31c90830ef21d545b59467168e1f2435686ab22222a0c24c84b10b5a2e8c5c1833f01720e1c1f04e018d26420c36487e50efa438c35a8baf21aa0b9497b8e00a4af1a4c31c90830d921f9433a826d054e0abc223812d24b2495c16e81130d6a0b7c2c492d7175e45b4aca5439a8721a0aacbc4b1086d56563108b96890b10bc242549d8b920ff2a1cc5a1143d48be34c862d16d50b3624e84252a2e48bc16687ed0ad61a52841cbb121062b74a1c90d525ef12c40a08b82a1ab19c45d89467168e1ab438e86b10d6a2e8c2ba85830b5a172c5d784d915060b940fb95950fc61f6ca4e905d163254d48fa92f70bca2e0c5cb859921a956560fb8ba309b219c48b68b9725ee2c642cf949d0cfe1cac2f29534a873420c56e86711762519c5a395950d5a1c7435886b5174615d42c185ad0b962ebc26c8a8305ca07dca43872b21c652743f38b1922da2e5c97bc621066250e4894508397624bdc5419467168e02e450f825d049236143d69082a5ef488497b9595893212c4a338b6b17062d1ca29c42528a5564e39094d2a95f179433f50898c5e4222a4dd3e7209642828a9c1f7241a454c81850d58ce219fc3f187db295e526a3bdc4d70b321dec8b642cba1aa0b2a941c4e109be155a392c1f105d61c94ac985e52505564e84a85e10e4956462c9867e9dbb179416542738a3e146418e93fe840b09cc10282dc9cb70bd416d857d204d365e6cb8edd02ce396aac7cd990d4e563673181671b35562e1968444aa2b40ac3b98425093a54548b150898b724222903c689240e175aac4c62d2659561e04b802ea7cb1d4c1f05213a7c2543c9f2867ea33b067428f919d0a31427e156830e8f5f16d42c9867d0fc641f412587af2426427a9dcc5b9277156166ca8e5902ce3b6a834c67120d14416212814109011ee617587b9220a45b2834c4a302820e1ca4d872b0ef2561237bc141070e41a437b90b12092561624085ef22254c5e314833f0b724c5aa3ac5b328e9560e16f91b89fe7135c7f955818b160f02abecf7709d23ca29fcc62527f155ee17291e6a7f34fe498f53178a4a4c5aa6bd4d70fb551d62999474aae70b945515569aad213142638f16aad340242648f049fe716747f955678b7a16fc51650ab8b6242aa935c6252a0e49ac98f55658e36429293ad0a50d3215ac93a549b83ee526aaabc7f124551a76316869ca9ef18b45ac53e38b6242929e6c24b27994cc629187ea8ed318bc3b45327a54a03bc210531d893e4612972c2e5206d49e61729487220a4dda8cec37303ca156a8b2c049008e53da831c6270b2614a4993447b893a4f8c23d4f5385620aaa5cec2e328052b6e31292792a0d295e2d985b514ad2b663f187a527192b5e294852317392b5630d8662959717241f94ac18b622ad6255862d0d292a9e12890d6890b0e5c25a8484952f187c2224a35a2ca1dba4e6c0eb04c906d604e814c82f305e456a81b515b21ad435c8adb15ae4cfc3fa873b139a094c9728acb26820b7c447c2b7061506d60da8ac120c22a9c56a8179111e2b5c35b8adb095a4c74951488f95aa06d45609061154e16cc217867b02f218f430586bb233a2a5c20193d1139906d60da849f156906d60bc957b15b61adc56b81b5152e464c55a41b582f255ec56d86b715ae06d43e6860b15aa0adcaab86430c522ad20dac60b2acd05e6ab98ad902f22b040da84b115b62ad48308aa72142223c3f686c52ad21156309867e82f32ad422a8adb036a05e409b8f530fb655cc56c8475093250a425b9099152e46a483147b78c2247c222ac7c9036a05e409b8ab5084a12642598aa7070e12043be86fb0f6e1de43aa8f530fb61f2cab98ad9146a46d405c920b243a05ec6b983ff08aa113c26a846b111e2b5c305933126ed1ede2598aa7093205f43e49069146905e6ab98ad9036a12643db87e30fb61d5481586f52aca05f425e8185156a50a456d84b3154e1f2451a80c3017248740bc844f1b8555960da87b70fb61dcc24c957315b2559454b9185156955963db87db205655cc56c8159156a055c16f80a7139a50a456d93a108d62b5c30592ef0f9228d29d0c4d5077610fa447c5a113991edeab98ad90f6e4e8454b8159139a168444753a18b3e123c34182df02b11edeab98ad9036a12f49d08a97091e1eda9d0c43f0662418e56586112ac93d4e24c877320563d4c240842515693d4e2b48387154e12cc55a916315b5223e16f916d26ee2b2c56b888b88d655320dac1b515b6222c31c87c9217228d456a8aa7017209446e590791f1522361be93a09117222c55384a91569) (ReplayFast.packedGroup 6 0x138c6248557028a30e42479297296e103a2abc5870afe02d41fb84df09c201c4037804f226e23b49e086570aad30e60a98c3911c2428cab94495892a180427184df074227162fa9107066512562c38137066a15fc05a83ff07ee0d6c06785890c0615dc2fa840f0eba1dfc65582df05b61a4424a82e505e2271224ac49502822ab2655c0cf081e05c43ae877f0ebe1bb405a83ff2302161c26f857709c60ddc19983c5092204ec6558155292230ec5f6810905265672655cc39097a32aaacec1211869566e2709052990b332c6428cc8a4ef137c271837524ed331666283d51975566609591d4aaa7013407e9552ab2b195c2a85137987e310405a857f0b0e01340288c0d07ee44dc61e558787ae0f6465b555d82f22ae419f8aaaaaa71394271803b2b0d42d60ed8235216954f611b825caa2f08dc8e540ad875602b2831c1eb0cba418aa81c04703961b3aa75c61529af184c50954d18a4a148c0fc54cb82ce2f42a48d491293b05840b18bcea13b175c84e9590a92330340b68bd2a873164c2cc8b9aa7fb4ff465b53c1a78230f29feccc70a1231aa9e0cc310a12311a86ad0d517354ee6918950327cd4ea615b93d4a73b137c27081eb27394e9e26f84e10aa14e761bc8556a72b2efc619820b185d308e6108c230612307297bc62727ad4bbe1778a2905c62b9a93bc3bb0665495e30085f5088948be17892eea2c345848b6521d85ba0bda5a2c5af0b662d128e3c0dd010d32562bb85f502aa1a4262fcc5f192a09fc604519983be42d28c0c6010bea11028b5c2f502f132162e98c84a29f17ec3018237046a0a9a88fcc47229e30ca885c2690c2a07c40ca866922d60a12884c6010bea441e1bb8440801b00349fa50d5832a288a627c0fd189d418e1be92829e5f0dec88f4f198b424dda77cc2511ee122962ba93a690f3092412988648ac318c435b930688f7109493b40c58ac203140358051009601c423d91c50d7221fc452887910f5229635c8617114911ee2b080c500a2012c30f847b10f60fd426288a58d1615d49ce447b8ac201c443f80c500d6014402583cb08f6465c43cd1070842221424d908288f7158443f889d08f6117c35a88a521421fbc3c790328ac33c640258051018a21e477c887b1146117c43f8f2f110a126c235889d0ac2400e8018dc507aa3fd2797c0c523ea21e278cc04b00a2031443c8ef910f63c64254887e9e3313141ff804b018a01347974ef988320fd243cc0c500a2012c0268ef9114a21e443d83f507fe1314797887b20c2221424e887e90f3225443c806b00e20f2c2108403018a012c0268f191b7639ec0b395689df3228c44a887900d601c422f8e7902f23be4831887b0842100c86a86b7113a182c8e6887ea1ab0144025909f9b7e0f647f650639cf205e444a8879018a0144025845f07ea3a4c262888521fa123c44e860b20c53be673c8179112a21e4062806b00a2013c025806f00e23be443d83f51d261314442848f20253be61e5840308423fa47a790090a121adc77c5083a0123fec1ea8dca9e5f55fcab44f19894e21fa77cc559200d3a4e1cb949c908f0e0c2f3447b8c4a189c4528e7902f108ae2de955c818b126422f84b9097a12ec115887b018a221425888a510fe11ac44e88471146465423d48478b7a18b430586950fde1e3c320852108f6014402691b110f20e0c4238179067e554c8858e74908f0144027804b27be225442384032781222619f8178818b08ac43d80c5097612644444e71832a0adc797488988d62274028804f00de01c422f887f084a15844519195221e22242ad85752772146c0bc4561884a123c43c8e71114a39e40bc833f0b724ee42b092f3111139e62e18637292d39c630586290b7a458c3f7878f0c821484894847b912a49ac444422b818a12ec25e84b9003a006c2578885029a11ac1158179009601bc038889d112a156429491811e3108ae028804b0b8a0fdc115857b10f2443c24788a2818b12ec25e84b909320144025845f1ce221ec25784b310fe2214452842508f605e42e2949707ee18cc2bd889d221e03144514e71897239c425d84bd00a2013c0258e791b5e21fc19f81791d2649c273cc1671df20f547814e7180a2012c0268e711cf20f546a34e938096171ca9e884688f718bc24c801d0036012c02684af0966053444288a51d2616dc34a847b0fde1d948ee4f159e2a142477d503b8b26535c9bb4d1384a2427ca5d4d07807a4e5267accf51a260a446834bb183de44225b5c8f111de00ba5a3cb6b168e052c5d894891c0312ac2568b2897632dbc254906116952ebe20c83c296d72dac5a34b97829652225b5c2fb16d52e0e58c86a896d72d1c24c87dc968f2adc254906115512c662c190dc95bb0e242404a1f8c6a1f3a355c0512751093e09691d483f307e43558b83049e2b745ce8a1e95070ba4a01424f849e2a0c5a38bae950707e48dc8a830b7e1aac5c184a50cde409c9f89341143e163c58c8b9703de48bc1c284d720752d1e12791b9150607e43558b83094a4ff450f424f83f21aac5c184a505ea2ebc50f94fb245d08ae1c6841907ed07e65d8824f15ba0bec0fc4225845615ac112424f97621aac5c1863903f20bfc541824f22f22d1c4c3842516d5261e25186f7070e07dc0a094cb09020c1ca758778930b18b4a8b4983891e4662355ce01175e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a441d080bb18062ff40c48c01012a2fcc06b835b0a22105c3ae877f092e19ec2bb8587078a0ddc01f830917ea2fec604813509c6196c35d80b10d4e41bc5a04511812a46045f984df09c2174c6049595180d062605d809523022fcc0c48c0720c60c245fa4189a4ae1a442888bf5083e0622288c09517e60c2405d418986be025492b918117e6075493b8bb90176012406b8691074205f401f813503122f340258f2f03c62fbc105902902ae04646278be88313495c8c08377026a00fc8378bf10a122ee404a8bf30d220e842bf858909c202d49d7822304821b7c4308703010e4b340f1818917dd02569b0857724ae46043488587012a0f14262846d08d643dc62f4411a4aa4e8a04ac4e509be4a0492b9277230202ec04a80d90a22300462c94cf04fe324204ac6e502a602ec04a8beb0822058c5e6441189ca137c9409257230202545f792771802104434883a106ee02ec85a94cf17e22fd402381c5024a4d345fe835b25950256073925723021b9c04a94cf229e02f2373c6e502a6039c27284df2502495c93b918106ee02ec01f86e722361efc0b184e509be4a0492b918101ce00fc1bb911b0dca054c9aa47bf8176047c92b918106ee2f5c5e88be117aa073c9a68bdd00920d6c2fd46e781760134373949d29951b9e05d8bcf02c6302a372c0e709ca137c940925723020ddc01f86e50dce533c88d804d0f7e303c1408c148f7f02ec0b38bd505022f6a3a0c2f1092d1b9e27284df2502312a372d2572302039c1bb80bb007e2fe4372804d22363172372c0bb17f22fa462e80bb24ae4604a67816717991b6e0e184df09ca067c602460381c2545a300d3b70d9d003600680aa8aab155414b8c168bf703d436a40ef8afe162427084e503ba0704837829101de47922fac3091789155e06b80d117851556024804718cd150e8bf830a8a2303649b34411806a00dc5f7423398f60c246484145812a02740ae40bb828a02ec26491808177051405d925717a608cc20884e38cb24e72208d257028a02ec5e9823306f218042fa84112506195c220441183ca4d1a119c2330c0217d426284408467311c61f836917da08cc5df80d50822138c0908123186a533c62044e38a2230bc85a8c310312011c62381d1006e1b3c37584e3251a3072271d0b51862038404e92c6882330fc1198bbf01aa2fb462383690a2230bc0e8804b007e447c9ca882b02ae313c12d8c0c84672fb4025803f09be139427180dd012a00bc07882330242048c61a8c4106ee533c1998c33223e1042119cc3f0a2208cc06d8c3327e64d1a119cc470a2230bc0e88c3f06d208cc02584e309ca00fc04a802f01e21b545f64233809208ca293c04b007e161c26f857709c60ddc09a8333238e0f12288c4df09ca06820a2c0bb028a3122208c3a1187e311c1b484df09c2036c0ea84170ebe1bb43a08109022a04840438c35269a07740f193c1185e2e3c2a181952991051692b9181098e1a442bf85870aee13841e284bd20a60fcc9458be48177495c05d814524ae144430085f5088213841e5901f2b0e12f4662414589c20f2c80f8c3d07aa30fc26f84e306ea0ccc1d09277177e4ebc36f86ed0c0217d45f6844102ae4a5c9bf8c0c8177495c05d81450467566c61e41458a2218042fa814524ae08cc26f84e50aae2ff49a9815518aa0a0464e4233846602d42bf85870b12180c26f84e1092a0fdc65e8bfd0aae1a441d0814f02aa32546148c9d05b6149c2088b4302f20bac4f64527967a27ac1758aa4882300d41b480cf0086148c2938411024632e40b884bd1975125630085f5028908ce30085f5196e05169ad84408177495c0a2849501761444663835f066a32d460085870afe02d41fb84e109ca155411993fd0bf632449b0827f18b117ee27088ed007e44243df4555998e010c05a8c7b18a607542aa825b052630622aaccc703aa00d4648812100d21dc466484c906463302288c6010bea131c220425b822e551a05dc37901760324066851124ee15545e140bb89be138c1bc8333074202ec36f93af0bf502ee26f860109ca17d405d808b0126144493b8bbd02a211048319353189502ee12d84df09c60de419983a101761b9c36e80ab0bf714442fd84df09c217d426584c70aa2470c33145119796137c272815526a63284600828118b1096e26f84e306f20ccc10e91990a2231ac1118c7b03d2161c2bb83c501ca096a288c21d23320de493b85550a2200cc5e082231785155626f84e1227d14462aa821d23320de40218c610db6318c0e98511098e31b236dc4df09c2470a2aac2230aa914461ae85108aab137c1bc84e10aaa470c89f81e518e2313413f8bf2892b137c27084e3187e0dd493b8333177e0e84019808b019202ac36f86db0dca02ec10e8495233230c4111913f186512563768043188e0d7c5f69297181a125461a812103ae1b4a24ac293187505160a28c43028a495c1ff855702aa329c60184df09ca06841408c5a828b0cd41ff835b24ae137c2728495028a155c0a78155184e2fac0d08281183d1a4630084df09c627122abc58709be15dc27183c522120cca0a2cc1d028a033c5df808b075652b20a2c5870afe02d41ff83f7007e15dc27284e30bea554c0a98c0d0d22155c47e814502e6311461d8c490d4e12da2abd553181a2fb42c3857f016a0ffc1fb80cf09ca) (ReplayFast.packedGroup 6 0x2402405c03f007a14849ee859b121a149495089108caf1ff42cd85550dca195c41c848f08f6204232bc6570c4220ac40b46578ffa166c37286251072195c40b860b20c2202c2de8811094e0bbc99648b38c1a1894935931f093a1f34362898312411ff63fe88db102e1ff401f843f08be01dc03c85270ab6166c459881c8ffb00fc21f845f0c3e1114211807700f2149c2ad88db0dca166c312855500e600ec2d18265167a0e1445987fd12ae243432385b12a0e094c8e887f10fde1e943b290a90bb6116429e853f0756102c12d8cd491671b94312860d1166245424e92a112de149498d910091671b9403a807300ee01e44594b3d8dca01d4039807700f224b449b88b3872e49aa2cdc5550dca00fc48d859b12ba149c310899b088a07e421785b1115224f22cdc91b0aaa1b9401d803f09ae166c459899b0c3e236c22281f9127a108c2d88385203a12748b187ed2162120409b883102ba07c417a8898916715542cd891b0dca184441888b32abe24f2459c91b0c5a418447a85bd094e2e8a454c385091e47422aac6e5007600f401f807700f222a4462904f0aaa2572454c6e5007a00fc45489ed116e149c9ee8621119a148445f860b0b6222b6312803f087e111422f88ad085e1904aaa88b293db1a4c03a8073007600c400c803d007e01dc03c904f087e0f0c1ff84c5097210642ad8957121a0d342c38d212ad2405c7088fe51ff6047c068853f270922a6372803b007a00fc03b807909ce22a42aac43f0786131425c84190ab647d4271910d202d138e34984e30aa922a6372862513da117c45487cb263e22fa454c8ad0dca40ac85088a920c217ec34c49ed807e10fa4e2c045235d25fe927826d037e18ec223490192c6149495089788dcb00f403b80790dca459c4d0899313da240446a904f0ab6253601d803f087e0f0c26284b9083247d44a684e3202d240637291671342240429389690c1a264c3c8884092031b944c991671342269c30589ed00ea01cc03b8079120225341c2848f13061f843ed878f0ee62714310839712d2156c23c92a10bd24f5c4bf49ed80ea01cc01e803f00ee01e4290853327ba44824e2c6e522ce2684305807500e600fc03b8079072e11e421185e923d524063729167007e10bc4808621088924064d089a70c16264c4e287190fc61e942ca896928ea418448049c5885e0e844c989a100e600ec01f807700f21114310906112d2156c48084210a66100c7ef83ad1a3124a601e803f075a0eac79c84b91e69241601d803d007e33bc6758cf1074e12e467648db885e00fc54b47bf89ae44ba106c20d1e491b9601f86e5087e1efc46d88df8962518246dc03b002a004c8ae482b807e45223dfc4bd28c111f62cf847c8f4f05c40b68e348eff35bc0b78d348e073ae41408ecc8dcf0bdc0af46e5807e10fc37290bb09764882372c03f0db717cc2fe84448d233a2c6b28e2a8caf16642d0881c8c8f243424e892c8bf722b424e88b28beb135c3d387090cd116268e486468b0f448425388e48aaf48c417391548aab241425388de89c7138c24e849b1201138e49484a111b50e5e1cb8087093251842718555120212a44944555895612b446d44e3a0c2138a293c61d2a71144613482e92a1d138e1cb80870932518427184a509562412271c94d093e24a21cbc49928c2012c02884e30a22240c82f8397129e127c49545118932518427084e389c6139625584ad11b9138e028804b0932417c1cb84ab094a2422270c4a9125512569d783d5225908ce1b6952e831318e48bc40ef81de3f741ea8fd881df0f641eb8fd68177106493e4095846e02f2004c0bb24ae002493b80950aae062434883a101de1bac006929709c22eec1498bc881df02ec0c4811f24ae46040049277012a155c24a82330a4200d41bb803f09c604d40778c6f0aaa1b3c1af84c5197d138e0049181017605f404a84c52689138604a80bb0bea2f0a119c0bb230202540be84df09c208cc27195952689138e11980bb012a4d22119d1810012418c2628cca801b1b74375800c8013025492b86910b0e15dc1e284e30a2213940048cc71902149c0e98c928013139404a82330012075c0ea8c70846713941b48232801313942bf8577012a495c8c086910b0e0f1405d817d09c24d140048049008612ec82983f325162f72004c18924ae138c05d84e50aee1a442c383c5023e02541d0817d0cae17ec12d80090efe308a272c5770a22138c92b86910b0e0f1437284e50db6149e373804906b61c0a272c0952302495c2bf858909c213940e18c6f0a4e51dc0e047038176062408f85fb04b630b4aa98c1a8db71b94381835b0092460409a8577012a144427192570d22161c1e280bb0312047c1d08377007e02c483786db0bf6096c0048c210eff554c60847038dca460409a8577012a144427192570d22161c1e280bb0312047c1d08377007e138437380b120de4d74004905318ed1b9e92b918106ee4d3465e4009806a0da42e984170ebe1bb400446e5a30204d42bb80950a22495c3488587078a0ddc01f84e118f6331c0ea80b120de31ac023865706be414c65b46578176495c27185770d22161c1e28189023e17ec12d8c2b2aa63062288d257230202ec1bb817d09be13842a88657269d08ce05d80950465138e04a80bb01b2035c63d4189a4ae138482992572302)) (q (ReplayFast.packedGroup 6 0x31f46fa8f2118f20a0c14090391c521ecc3f185db0cfe262a10fc07308f601dc12f85c1070601e403a83a1084200f401f84990bea087c1ee81c103de092463e8f731bea3c8463c82811c521f8c1d741c18a4e20a40e088388beb00c42938403131620a430982f3096224548408936875f00f4039807900ea0e842108f211bea0a0c63c8c7d0a4e00fc1d783ad0bea40e43d986851316258c2ec852127b90f7601d803d19ae33b467d827f044633d210fc07308f601dc12f85c1070601e403a83a10842004c0608527007600f401f8da7199e35dc696821f1b120f7c1d7820b05020a0c3a8921f10710886039807900ea0e84210801308f6030401e80b91aed0706201859500e601e403a83a1084200f401f866b0c26070433f867d04420eb479a82811c09088601d803d19ae0a04676421f807600fc6d383ad199d070620185950b820e0c039807900ea0e842108031002611ec060801700ee1f8c3ed87550f4a176c2ea852104420f745ef833529fa531410f81c11af908862018595007a088411194fd18d232cc5ff8c57052209fc64748418496502203ac075006300c44c98527134e11ec43a92a30fc61e949c68521007a00fc42093dd12d12106018847b10ea149c4d392a30fc61c3ca0588409057164c9164075911e20ac03a488f80ea11ec43c882880eb149c447898b08f621bc039807704c6172403a803b002600f401f80bd0966224ca2782c11336233415b85951eb63c6c6f78f5919ee360c14083a902d6344a447c88f112718c435b9178911f11ec2e4888f03f2219415b93d5112612cc99a488f85de11ec95187e70e762264447886a91334a8c3ed905d26f24fac15b8899115318e417d9466914318e417d91448e3f09a49bc871f2a61220e9f3819520ba410242acf691a06083c794482b88f621e41288800902f185491240ef81de369c6d483d31b49149e8b38527006211ec039803b00ee01e440b86b510ea25a44d0899304c6156c2da82510a66512c4a68f871a020eb446a48178a4e11ec03a803d00ee0b0440b885b10d639c4400481788f6450c03b80750582149c40b895d103a0adc1248f5e902f11ec8a1807700ea0b0440b8831056e20a41288f5e902f00f483f47fd8b3a17d2018d1670061191e16f85018c2e1ae434640318062191c28094ed105100c632380310a4e1404a0e94ed1039191e280864729b218b448d46478062149c4ae85010fe21c3ca058830874b41249bc4031874a11ec039803d00ee00c413186471e5100c6018898b04a214021d2c031131614041288031107220ac3238031131614042df866d08f601cc01d803f00ee07bc2cb819504be258c7bb8d031906186440b87fd0f6623341d29038905700c44cd883929da140240bc03d007e52e4281858f283d20461d58f728c8f1a4c8b386ba8aab09a4942450188f6219423d803110de149c42d8501032a2002280c47b00e601dc131847b006221bc400847b0a4e216c30a803d04a61e4479486b910d5138e01e803f0a0100c601d8031003200f401f807700f2205c2aa882b087e459c2718647209e0f0c2ad83ff0832131425c9569069a405c79f8d211c223f9408f8ffb03a203449c24647807e10fc22f88170aaa20ac2719167102216c401e88c50c1622b493585210bf74f7445b45558aaa188430d8817102200fc21f845f0c8e138c2fd904d106117ee310861b24d627b445b44e3807600fc2fd8baf09c5191e40887e10fb61e3c81588550c4a4c7c323950690ab20442d8891b22c624f22aac6210c36204401f9061087e117c42a87db0aaa40ac44148558c120bbcac84817902e4a8c40848518c26260a40bc7db205600fc8b388510c42215440b9061087e117c2aa88839236428447a45558fb640ac3f0878f10221a4c03a807300ee01e43129507263e155243ec12920ed21568b388510c4220442d888a90cf600fc21f845f123622cc4864851a2ce1f6c81588110b6211ec415881711522144a73891a902f1f6c815847b10aa539c49e4811922a11ec43285bf102219b445489371056418431088ef12ae0e0c85088291fe61fc2408c82908f600f443288bf03de413c177904d04924fdc4ab480b85de479a3fec03d007e169c282477ba23a4292372c5210cbb16c42eb46579eee0ea4681459b8b6242a22c3c635254206fc32e92d30555096e022825a8aab161c486447ba2ce00fc21f8657102e11ec31087fd12c606542cd855500ea01cc01e807700f20e5c4828929056e0b04795447b8cae155440b880b209a1f6c82e902b0c4211ec372906127ce220a372c6e50cda20442de8383214221f448681f105d21dea408c6e500ea01cc00c807700f20e5ca00910111d5202e372859b102e188432b862508f6202c49692ed0a4a1484408480b807600fc21f814b02ae12f49c9447b902e1824372859b0aaa260c3f19141091e11ec3108657121a202c91848178dca166c3128555102e228430588db13061f843c782b70c85236e2cd88a10c16195c46d91f0914320ac32b87fd0dca25144808b9d114124063fe882b128a15541c2859b12421094372849d0c4a493c09b84810d921fcca1348db90561b942cd807500e601dc03c87db20560e5ca838936902f00fc01e852127ba20ac2cd880b125a1494408d2a11261202e01f803d0a424f743fe86e50b361554405849d2326) (ReplayFast.packedGroup 6 0x262443689a5123e227e48887ea90db16e435b87c910da094405c892f24320bec44f93790e5641f4936492f923e12c43b4894291d312c458c85609173544c833485f867e12a46d84823a30a42141d9c03300720e1424783b28e4700dc01c852309dd0a260f88269006600dc01a93e70e561ca4387872104320a242f093e0842b08544bb80390e464d048658951104625b435a850112fa25cc2d8825328951c8e10a89770e46183c30a89732aea2542391c2df042a25dc01b80350e460a24134916a8e470b7c10a8977006e1c8c38782f5104605e40f888ad12d90fc63878210842b264c30988230b4222e43f1870f006600dc10c81ef10be07c40bc83f1125e1f6c81587e10e420854474803505120a2c2f582b1215a25f48dc924f1142054c0c68cd287e322e43f1870f10461684019803707e208640f881ef02f2535442f48b9a09a208a428c4b123e9005e3a68016842b08544b647ff806e00e4278c61109e10fc616f87ff05d625e40bc4215842a22e44289061125d08562c9838d042a05e44c5892f104600cc01b82eb03e20864384870f20ba1f8c1f884ed826e4e7a10ac99b0fc608548f88822842b0e342c980090c2225442d389011046217c27692e70429266e1c680090f4a266c30889510b4e13b4480885e93371c3c8a0838d0b2600e4004803709e225442d3890110be208c10ac033006e0852276c5b50b2644a429084ed1045264e178882290a3164c0198039091e0e141d9874d0fc621424c5c98b05d6208a4c5c96d0b2600cc01b882303e2086438787e322da1a0c4a8848f235222e207cc0f90211004e00995968d57004c35547d980261f62195c0130655260e009948092ff004ca0d448d8026123220ec013083907fe00981fe886f004c21b4979802647f24b7c013224d25a60099138814b004c0524963802647e24aec01323ed255e009917a857b004c15e494d802644aa4a2c013204124f600990ae8733004c1cc49378026430a498c01320dd24b6009906c805f004c01740878026021a408c92d10223dfc1d48f7490230eb4408492d99fa33ec1d38cf89253291451f876914852486520824913b1246e4a4892511fa1da44bd420b9a1e082c7994915a112244685390a0921b5594ac848db8b6a236a3abc16b0ead0fc62d083f0801b034400642cd8c5a0b32482c60d262d23162c888c4917f167445f4079880601e2480c6792245155e0f8855691f70b9c88542738b0609ca3b4c5b90ed100ee306803a87cf038c1f348f585e23c6204ac0e1012923be17c897e91d707149d6442b88562b7225ac4b51d2523962d88a5691b7165c98648d58c5a4772466c66f243523162d790fa917f0b84a0248b784d254c2459c60d25d11e463078790915b165c98748999dd23db2447c60d28252236312940e80771894a08400f80724e12005c5f72605001e1d4800b0dbe02ac003800f007521e6362904904d24b7c2b282c490eb18b4909486f855e0a9c080942090d73a046e381671e252196a8387e91e61216e17a9340909b15d42bd83f6909303cc08b92ce9073339478183a91de520c6826880c9053066c848481d824e049432248018c4a4c6ca7c475780a201340b387539ce60f5473d468580a2012c7828d6f07aa3bea33ec41923460fd49ed92b68caf004c058808703064e821f8c1f105d63b7433f43ed87e20fb42c64601825a4dbc94945fb8eae1eea2fac0131119149e019860089c73424691863f1a3911ee18a835906490f9e1f380be87bb01fc03e855887b718a42d9833f0a520ebe285875307b50ab621784408507186c220421f86c20da47ed41c1806a00cc66840c18b661e943aa840323d901e61c185b307b501de77783091f4101d601b925c80e70b3c07e82ae807f004c043911b03d2198201ec013009a44ea01dc039075200c61b091ce803312cc1a640178fc61a0a00ac2ad0615004e293801900f201d401881c1043e1484009898b119a138c4b1852312f20d34a624013843e14840e0803d007e004c2fd81c1002622fc23d884904a2087c039807704c600c401e803f0a6655f435b88c48027087c290847b00e601dc1318031007a00fc27180131052200440e82510a6655f435b88308027087c29084e308f601cc03b8263006200f401f801310ca216c43c85332afa1adc4354013802616d4309803b007e4f441ff83c28027087c29084e308f601cc03b8263002601d40608015002e006401e8b6b12ae21e40ca80b91ae9087e0e0803d043e0a0c45f882922ae413c4ab4283843e0704293803d04be233441c9157209e258a12fcad92545087e23d80750a4e21bc432884d0c2616cc99488008383087c03a847b0382213447785b50a4e23ec2cf8031007a00fc95182510fc61e942eb85210d6e23d488a93dd11c9087e23d8073007600fc03b821f04be098c32b425f80ea0704477847b04a2213210fc075038223bc23d884d04a201cc23d807704c601d40398079074210847c141c1838211ec43285b30a4e21bc309840327a220020e0c21f038108861ec8f78843f168c0f7821f070600c4293847b0442100c4c5866b05e641343f187e729061cec4b791f30d6e07e415b887906150886039847b00ee097c03c80750742108400980c100760a0c110820b07ba333a141c5a303de01cc23d807704be17041c1807900ea0e842108527007a))) (q (q (ReplayFast.packedGroup 6 0x13c62788189096227e43e88a02874b283c3e489b704a21ebc17d89cb0f920e9444989ea874b26dc0fb920d074a1c5a3d7c7c90f5e26da278c4f10c7a47cc5069461136e283c2a8825d101f14a41288f8c90130bec95744f19422468490c90fd141e26dc4f587f709e20bec4e544f184a207dc90691530e2e280c82486c52a1654d42788a128deb28542e188091426203c4f588930966284430592230fee19fc4fc87e10fb6109424f862923261d9437a89dd2346513c20c8335016a115c22f84cf02fa4cd40bb81411395203e50a880914260f2c3e889f890131ad44fc8425261227ac88887c905f626dc4c389ca8fa327ac3e889b7017217041c384a310121de43aa87a507c20cd419f8a0d298a14849c68a0e90131f444db842513d60e1c2518481026e05044e592590d6e283ca468a108fa310944f5838709461f4424081370282493c4e547d19012284430586c90fca283c3e895912b06272a404c6b70f91201e1c284808fff09a417082c48ff3148429492a114191fde3fb82e113951fde16f94328fa30b9491193768f5f0874507825d1df109de50687ef0c1619ac3d78a0313f210949148277141d1ebe50687f10f3a27e450792430f5d09de3f686c50fde1e3c305959104ee523a3e3c0090c0d1eee25284ad14061ebe83089ea8f5348ac88089b711de28323cdd033207a494a3cad44d0fe10e8e2d881f104a60b8c11c854f250e1ec41d1479386c60c923c6c2690f7d1e26a8e84408f0b425482592528e9f18ec829474b8666188422047238b2a1e941d187aa8e3303549d1471389b20cfc3d4471185d221e2386c1f12a461cac164465784a60924523464789be1864303446f8c66152423745a38bde0b1a2abcacf246227422a7c1f10b62094ca77942e8683128c1a0854f0c72126424f8b2716d21ad485c43418a9e127c251834116ce224c59343418946127c2a7849928c22c9c52e8b650b920d0499a81788683164c172927908ee0d022a7c4990aae168c24f91f30d6e170c99a94610c72191c2a78a2f04a2170c99a91f30d6e2ae43059461145e18e432b8a91091e1ebc4e34657945e16d48d48419289e2acc9b194628a9f164c17281410a9e29849bb87db20ba47ec4d9464783f22adc52f814124f216844fd45a3893247cc24f86b50b462db22f2cabb16e252f453145a3a3e61ad42e19335157651848f986b514c605048f986b50b8618e44ff94710e5647ea2abc49923e6155c24f84a30d6a2cb22abc4990b864cd4a30849f09462a8431c8a4f0b862ca42a7c1f705ca16d4128859328de1cac3f1854daa6a13c62f2959087e30c3c8a587c68683164c34187e30fb61f9c83e905d29850cee82983f68433092ca2242158cde54da001c2190676000c1f84017891e4912002c59909e1000e10a8003000a25542cc86110ffe1e143f091f1104d001600b888b1179000e10a80170b2611ac001878b0e121ffc002854d07660d022a6c2f1068310fc1988806800b0014178881a800b0ecc40d4003842a00e401a800500061adc8a3805d23860de47034003a05616bc001916312ce1e3441f4003924e000c291890a800b40ac2d78017000a451c89488d322c622aa002c789002e1484001800500ba224c35b854d0a9e1484235803900660d043f587f7114e0cc415e80b11a290d06455803300720cc468a87f90cad000e2d7800280bb186c23586b700b718c4331400591a646a449387eb11fd000e3c4902b000a000c02e805b0c5642b48b194d90fa21f141a092c903590ece019803704a6084200bc0170b5e167c1d9874b091e1d343f18719070a1dcc2f18479094a12643a787bb0aae249c35b8893228e468429093110baa100c42545578b3e0ecc3a587732639005e00b82f1104d13be074842087e30cec10c83f108d610bc14143f18c36085400483f10c2613bc35b894b126a18ac2db85932af64c8444044ef85de184c30d846b006e00d449a92a30fc21c8414582b12ac10fc62358215126a0bbc3098037006a4a8c3f087db0e4240ac14582b1166e1adc85e894a87630cfc2548ffa8677086441785a1042a0cec49d83b10c22256c48c849f07e2208c46143f1a35244a447985210ed10ec610c882f05e200cc01b81f92b22094c1f887e28677086441782f10b42085419d8613217d0cee83088f3042a00d44cf84b1123210d419f84a906aa3822144c33f0675005e2cf848f002e0eca10cc21510da086441781f904a6187c144899f0d6a54ec346895b05ea53442ab889685130ec481382df05ea0a2444b43b18b4a07e43c6895a8433086435c91c5232a209c40d88070b5e1c8c3c5879320561d3c1d888091126418441f881522c6203a10cc647116a168c23586b90c2e00cc01b95750e1a255486584ef0f2a1c4c10c81f105ea2242277c037007213bc290879a8e1b00cc01b825304221c3438487110f0a1d3c39183b1205616bc471889312ce18ac11c94d9110e531c42c48b58d7247140198037117a191c1298211232a1c3445a87850e4521b64cc846b13320854019803710da224c4d29061128620dc48f849d1312094c88087f10e1e0bb4108478d8e461e3498c47238b221c8a436c8f9042a21b448f89110c6a24bc30c865f0d6e26944c490a10fe21d341d89129119524be4b0852313110ec601980390706165420183b092231484436c8f9042a) (ReplayFast.packedGroup 6 0x39f24f6c4bb28c21aea4f5c1250232374a4eec7a71035272e6ec8d2902e237da350c67502261a8431c9074938f49cc6f68d88936f05a46c545df9abe38940b98ec68bbb3b246c681631d3906160c18185010d15762ef855d0bb9269e7b78ec102d2391a4d0ca5314c229ac3b48a7c933f164c305909c9337363c76581671c99266674f8e4d132705bc7c5498b84a609444da497da2da184489e497784a609444de497384a609444d8496d84a226ba4b3c9e3080627c24b0c24712c1258e2e3949692c345f4183895b86063b6a4aac4c902bd16ae27985aa840734946eb81671b9d028610180a1048125460668d6a89e3156473c8086835b094c2784187830e06b24a5c35b1fe10db6028836d010d25160b38e1e8d4319d408986a125ad250e2998523143124f60218d42926b05cc6b9411181e60442222c35f04b50c7e8ef834d063e1112497d389029924a674381671b99249e0b581671d05247e0b38e689007094c1288802923305a47e3491181e611343b6490b86063b7a47fc49f136523e66f5825b1c6d23ce45a86de91c70e9c9ba431586c20c5480848d39dae3b1c1818ee09187230c46981d5038e3d1a469c8c31e82072c7ae48c38392075c0e98f42917b3d240e38f5e88f74acc23d48b583ae52a2453c5332771221e785940123be00b4a1545898c160bbc15b858926ed220e70c8e8b02ce354a348c69102c6058469f47a78efe1e9c0b081651a911dfe44187a70efd220e6a78e1502e63a52331c1210da90eb61d688a71a3e0e9c68a45778d66185c318868b0aea1aa425e86630cbe07ac2908131056215dc33982a709821264a03868d232a4714a85889302fa06140aa815105ea099449687c9272e0a4428f80c30016221c44148a787520eac7f14883914e22d44418f82916b248432b892913861bdc4ed48a7947e2a3c9f78aea910f221c1d6cfe11a360eb48024887910e0ea41d38d1e910f36ac754816d1cd9220e6c783d51ef9220684183d707a636d243cc1cf03a63ca242ac361000d082e42a8cf3041521d695f8f8290db34c46ed816d1ba9216618383091f1d212e17581f10b4252bc162473d82821dcc82e920320611b7626884cd0beb04c407685f480030e9c1b080d5081e1d7c3ae873d0dba00049c3483f831e066a21ec5f90c0a10f2232c02301790d16227811d009200cc06a92c508ca40bc3a385290689209e06f936d07de50f2411c4fb03390a9e96b932a80e746e4927826d05fe18e415382af00e65082410c26905c2184c43a43f185c20fc240fc5e70ba6227a22cd117061a046409384588f4f058c3d34393a0fa0e4a40dcd511d12059c70b48159de20eb4671480fa10e15ec9cf40e181c2021a3fcc04922491fde27d930487ef0e342e283f68fa3013402782a48f5f412c9f147a9809e077c04346f58b6216fc4dd43fd85ce220a106c57b0aea012c02883fc841334341068209041e33fa106c20d19e1155674f8eb30ba63ada01cc039006e00cc67544ed9c42059c6ad43a593f213b450184f1026e0e9450a95150fb6283c13b92a3142513b627689cb029613c213bc27709da272c27882cf026e0e9450a88210fb214045018a110c4a1294a1387ed21624fc44ee8385090210944fc44f189da272c13684f11cb6284a278c3a5142a13c450184a50aaa1fb4362922305de19eca75867e8aab13b44e583a50f522852278c4ed13960e9450a882120c2408c9c9893d13d6277424c82df13f216f431684f11426167ca75932c89e313c4276ca0f0aaa1fbc4fc84ed14220e9450a862d0f1e283c1618277074a0c043fc957689db13b45098a0f0dea1552276ca0f0aaa1fb482483a5142a185c35c850105be1a2c8c4857b24a613b45014555874a28542d88ab513f109de13b855529ad145e290957684ef1fdc50888210f5e272c13687bb1406155450983a5142a27e4212849d0c5a50a43f887ef0fda1fd413b907d0eca1e3c39d863b11de0adc4db86430b7e14843e881ed0b0a146428b81a5066a08b422e82ef02ce0c323e8c6c5216209b482382dd05be04dc3e847f790421ebc4e5826d0f76280c2aa8a13074a28544fc8425093a19e431a861b0f8e258c177942905ba1fb409b90b10d8a1f4624085630cfd1eee0a5894505b91ebe3d783a50f7628523d7c3a5142a155450989f921b21bd638887ec8aab0e9450a881b103e1bd416f82f5139609a4a018a0313f218b425594d30aaa1a643b2908d136e1fc43f687552092494c1628137027a04e42b5857103f652241f589eb141a422419f87eb039606b41f0870102da1afc213845c8e2f0e6c1ce802e8deb432c813857b0afa411c4e586f50d72284237ac3a5142a283c2d88625267e1fb482486f514060b848db46f5a73e04dc92943a5874a283c37a8a0d0d6e284429487170d6a284c305863928ce27ac3d7948f0fa61e743f589f88f5f0e9435b82b714211bd638b86930e3a12c437a8a028e2f1c5c50182fb1396050417d89cb074a1ad450986b71422182c91186a70fee19fc3ed905d290e0bfc4db4717874a1ad450986b71422182c9118a0f0d4e1fdc33f87db20ba1f8c3d2939320c247d409b89eb13ba100ca5d9253136e0bf44e544f1939620843ec43a58f9226dc1d28a1109e2272c17d9111141e09742a8880f141913c63e489b709e2284c0c4950b13d6280c4fc8425130d)) (q (ReplayFast.packedGroup 6 0x174c73e4a439e8a14247be49c78aea5492381c9c70e0525165218b4502c625125a2cd5902c235124f5c9eb097a05625a1c0e7166d00fe01f806f04c52d066df8eb302da39f2585c42528d12bae11b907894a70c14ac7496192c2294a56ec0692581001e0039585024a125a56bc25d24b60bda559cd031a46174c68d4aa1954237e224bc0d927560e9c3c1849693d727ac30f84bd001201a4259885902ae4a2c5094aa19c26174c70649eb80d227aa52bc1631b4529568028f890ba64052527ce2d1682058c0b08d409427284c5278d5d02ce388a527c16302c2353240dc81b149e058c0b08d38949f357c0b68e24948738c46b5816d1d21280e5758e9e93db096c74349eba4b20bda4e5d06b1d9526de016929a927b0e348b74927924e24f46a549a79d5a05a470e49a1812e02ca4aad04f21a606341394951a3be0cc48ec422184423622122c045048924f60b48dc8925f10d4196489991323e7242cc12f10b107a682986da81c307a4070439f873e3b92485c42f086a47d4a93490587523eca42cc675022618e496b439590b20e522eec9370bb923e629985291615046e4db811a8a2b0dc41a9431d8cea51b4a62831d0a291ac67b783091dd51a862d88b4480d3132403445dd8c42562c01743f1a71624ba1e0c5cb04810a3e17d925e843f09441f840698d4201a432d8297025e43dc33a845f098a11a425d86b526b24e3c160828f0c720a4ca30901b28da070c0f1937b0aea160c2bf835321ba4a749ee83c1043e044c9bf80c301e214ac2ee8e031ed6095c36a811f1dc9177658888f90bba09444d085890d611a8625d86a0873f0e7c7cc46a18d421a94034812f0d6a044c07e8159266a0bda47ccded14ae174c4e58a03023e1b5402480431b0d1ac65448a5514ee298c4828a7e8d431a8436d86b10b0a27ac03486b526fe48740ac46a180d2002421d812f0d4123ce2c985972a551a7e2c993230b550efe56b83bf172516ae30995908a57012402380431af501a623580690a5604d40f182c08a6b009447c452b80d214d40c682a48a0b0dfc87344dfa3560dfc4854069897601a210fc52b043e3fac1ac8fde873f0c147d7435182ce3672122c0491279046e5508dd102363782034c951048a11ac29a871d0aa213144d3403980120c648f1400780d200e415a80068383290c0e088f31e0e3b4c0eb8a4e838307046f24037806a00dc0198cd2865b009ca2d42d187ea0dc41a842458a6a188412285050db64ef2122c24502ae255435a84690a6a1c74827862109be11ac33a8439065a2b743ee814702860b4c16886070d3e27b42d58559207e1634037819107320e7a4f6c4c513da269e55989a693db27b412e4add8d6a0bda559cab315ba174c7e681691cc92b767e981691cd12ace77685d31dc914d635a824512aa0bf40ab421f86b6087a295c5350a7a14ac5c849eb8bf2456247cc029029911162be9580848b12ec235824526ae04d49ac893121ee4e3c160946d0386131456e835106a627ac0a9844521ee515c47c49eba4721ad43cbc2f702b109164f580b1048a1e5ca3091ca84f7054c13d479782a61e5c5a147a18f4237cc5598dfa9687054c9f68d6304fa37a2122c24515bb51849b14951a8c20972122c77f0d6a2544122879693d749f456e81530f2e27aa03ec07d07ba156c31b85c30a3e188418f47a1a52e1e824f5cadd02a627ac9f68d630606177a274c04509d12d066aa81671c352cf60b58d3295bb27ac4a8877e94230bec17b4a039d12357c0b88ec6921715642a881e5297d0e56761890b1da50d462e483f907ea0e541a849eba8b2025c35a82450f2e1dfa4e3c0d7138d27762c9853312f925464f589dc8e0725444e3427b8e0609ea222c44504ae271a222c445142127ae18493ec936f047c4f548f995ba26dc501444591f23bdc7188de5088a3c1a47cc5d311f1254606d8950966f07a427848f991f20d6c77e4b2d839e075c7934ab3860637f218ec31d0699293e77a825b1c61283e119831720e513a602380431a6d01a60228ab280730ffc77a8ed519be3b6459e8eb91da20eac36f84e923a5001e01c83ff14863bd403486d30e8a1b7c59b8b2d149e283c0038cdc965b33940038ef2941f283c527cce12766359a507c4e9074e0c9a0edc04f03b6021a3d0cb2d1c760a0472747038e0609f413f8eba8383293c6f381c11a4e37446688de1141e37aa13dc7a11bc209ec6ee4a4f819e036469348f387fe290c47992970dde1b8459b8a4f167b3b5466f93b31ac12cde7888d71276633a2479c3ff148623cc69a4b2d84fa09fc71e47979b3234ea17ec2cf05ed091612e879705ee172c0ed820105fa0912593d1d51d3d2bae76581611c992b7669c89b70d4e361256ccda31dde059c7354ab3808634d2508cddf1d7a3b240e58a109543048408f81171c4d29761b0832494af14fc29b852d1721038602580e091074e2405946918d22220a529cecb1ed20c147af435f94a6402c1af8fec94a70da41ad8ffc949f0da40eb825a948b4ecc7c44a439486291406a80cf1999291667180c91ad5290e06880d90196333a50ac4770921284e74b8d7302da38e2101c7a7040528467618ec91c4a0da412d48f3808600d466d8e371c66389c9d9812111e5283e9d98369008a046c0eb9132941b28344dbc167136d283669c8a0382d639224fccdbf02ce) (ReplayFast.packedGroup 6 0x3b021fdc8491eed0fde7398e830a1238fa1e0c0d508210eee31092d886ff1ac47cf403f91f200fa1bdd44106f6128424e8b2a86f72cd42538b5886bf425c84d865c8677151c119407d80fa20e2196c5750afa08fa03ec07d10290c667de8fa7060a3c12189d2e70bad0b461288253136509de7878f050756339a117c0d9019636ea107c62d0d2a430422d4203831a26dc0d041e987ee02820efc717273d07061d383ab1a21066696e85da820f16442cb83a481430e3495b833b078500fe58b8b0e801f07047f3400795ba003c0348007014200fc263919726fe041a01fc0a100d2001c8f9803f1726003c0978675190a044c07f863903d1041e404879681430284034810706f60624277410780d2001c269800f25a6028401180e5016500fe007812f00d2001c33a8631233e044c2bf93b4801f077c050800f007e01a4003819909a60ed41de825d233608bc9e740e982d605a46a6400f83be041c1bd8069000e0284235803f01d247cc28a928b08420cb41d08b930776104c1cc81d501ae003a0ccc069000e028401f80e9020e0dec210400f801e054ca2b8398801f080c3d3877f149e047c00789a6820f00fc0348198807f01a4960803f098e01a400391f30cea041c1fd8c85255e18e414681e98d524a74a244107807e0284263814f00d2001c8f9846b17260c4c8f990b903d219f201fc0a101ca01a401f810703ce4b0a083c069031201a40508133000e47cc01f83fb098e2a840a78515251611cc1af846b13320b042e980db038627b201fc4c700d2001c107803f23e60c649c8403f80d2001c050820f23e6145413b813301ca05540a7803f098e432c2348b4306be076c44181c3020e0b445a04107848a21b4083825b01ea388a168c0cf0816366c1778aee83b7220484f9082807f18c48d08471007e076c2fc82aa841f02840038069041e131c8f9927d05a1083e05080e50266053c263846b251601a400391f30a2a19d4189837f274e1ea410785cb078215f404c431381424a2c034800723e6145455084730aaa03d44cc83130ba6074c7d64313806a09141af8b9108e60c4c20586d4883f054c4b04313910250fc17ec0cf01b6363a074c0e909a5028600380690cea028417e92d30c7203fc354857f253a271a17ec0a10626001c03484d30832107c0ab91a5232e057c17e8ad8862701a400380a106264ae2209c92728c90e6671c89351e2d0c66a9e82d084ef2bac8cd90788417250c13b41df80d2001c95a40a1814201a4003815f02ae077c8ca861f25e20bd42fe892f2a51077e0af880905ed066600384d281432b7403481890141064606980d51f05041e12d86631cb10286034800723e61454050846b098e432c0ae937f2786041c28283fb10ea082c44089f305de45a2083cab314aa11cc44083ab15de0bbca6640a188d6131c0be8069000e47cc22f82df001202841238107232a443c30f82f525e215d442c825d0c461b6c357823720a60b442398881061e1ce439b870f0f1e40cc59d8aab117e27c2083c0a100d2054456b40a1800e01a40508579221d0286003846b02a20024263806923e619d40cc837f0ab20f742a881df0c42216418c90b90b920b442ff85fd0db6041c82984f307e61d9c050858b03210c660a884c700d2001c8f9851507320c649324399841e0c6687082f6841f26642098b408333054400484c700d2001c8f9820f2172172416885f30bfe17f436d804b10b2041c3c49053030a0fcc2bd83190732066427f420f80d21f249328069000e47cc28a846b098e2a840a8855501ea002422f84e910b2202495782930c4210ec588820e89d32954559899908e622041d585d30ba22bbc2c48aec88e739f480481731b7d104e440897287cb164c9e99590865b28342ef4313898e4ada107c20f075a3ea47068fed1fc20484967420f875a22045778a3f245a2a3a0e0c3d91b7100fe2398471007d046e7648e4b02ce3632073c3a50a46286a058c20f07523cda03ec3ab074e3382018d58d1dc5001e034800716d201a44f5846b01ce0dfc25e800726fe01f41d08b930c6e054c05884b3097211b44a8895509e21ea40e09305253e070c1a68313166e1c0c08d841309d221d419683e500621e821f2c6ef27562e72196cee312b63b2a04bc83f0b1901f64f58007012e5164235806913d6039c1bf84bd000e025c059815307ba12cc888807d0522258213dc7310de1039e1968069097212f44f5800726fe2b644e580e704ca079c894914d02a6294c13d432d897212f44f58007012e4dfca2c80691395001e4f5800700d212cc5dd400793d6001c25e806902be2ebc167919705ed001e23589eb177212c4259832d273214d4373953b0382001c025809d126e187ca9441c186fe0f92003c9eb26fe11ac25c84b1096612f45dc86e72a7601a419693990a6a068433d846d08d20ccc4e590f703820914ac289f912522e740eb800717452eee3e491b48dcf2ee425e86e6977312f4259846b13d601a40af82cf175e469487f935900ef01dc7b8419186fe15641f2850500de077c0c885dc975f12f403489eb26fe2b625d1cd1f1e263a04707835f2551272e4e589291336174c4fc4a5394a656125cecdab02ce39b24fcc9f91e112e4e1bf855903ca4ec25c8c117024239625b8c38d20cd290e5218f8c96d31f249b14b6781b6003a5a2ce871c9a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d8c29a89b5138226fcaa1940285972cbc8d487b905d62cbc54189c10282164c0f882ca95072a0c59747b994e605043dc89ba85d72cbc8d48419112614d49b183c306422cd40f882eb17ca29d40a087b897cb182c49391030fb52cd64dd83a5137a14cc1748578965f418459789dd05d626d2597d06114de29a42d887a7136927768d4906114ce1064449853514d64d8c1e1832113ba29a24c5c44f089a3e92298c531094a12ac5ab4097965e025c2528b2e85e70b94179496d9316524a32bc65712da2cd25c9d11d267d176629084030b6617624f5c1f7244e17b410a445393d6114c5c94b258c5e0eba04bc4ad1649002600480968c0f0024303464980121922325c0090c95283e0048a0e854f0024153409980120262300c0090c010ede00483b687db00241f649018012240250fc009143d028e00480a297c30024a3d4231801208c2082c00902092f7e004939697bb002496b4bdb801248d25ebc00926412f56004929c8f9f00243e7458d801216325e9c5d306212f4638d9428979b16c42db8ba4979700249924627979a2f2a298cb87093e2dba15cc627057214c43214bcb96ea127c5c64bbd8d3248ac3b78bbc964b12ac59249ed93da189c5e54bcf8ef21e94a3e4bcd894a54625e5c5af2a112f269508178978b14a450e4bc385de56225e0cb2108062d3a5dfcaab08062a6a5dec62d14c10a6e004829a97230b845c84815893a2052165c2e90595052630281488f1310c43c4472785ca1c9a379c2e10de5153e171854e8b7317f42dc4479891e426486f85e1070a17a4a6e847892ab469c4aa43fd8b3a0ff21a2c35b068902c61d580b089bf187426f4395848e0e525ddc3a7082d25f6177927e9173173445c4937824a04a476248bd926e1102441c88311790aa64be82a8975f465c5d74bb9885e48124a5c36906ce252a5d7c61f232a475a221c93708852ea6312930b0c892e8e2d4945c88870cc43108442845316fc1144a499be23d5c13f8f1e826b196c09a451392ee07e21eec2b71491003e00783d307ae36ba10dc21b0a260f725cec3d707a6361a538c5290a6629c25c9cfc1089e398204bd30503ca169c04b4b918c4a0adc134931525552da681690f2962314845884b438cda16fc0f790b28cc3148433044538896114c72f4b3da28209e240ac42510292cee2129186835b25dc79881ac966f1e445894931855e0aa49ab8930966b195c4f04b2d849227ea595c9b514d229ac3c88a66962f1484ab545ff8c5e18a45d5434b8c7652c40ec834b0bfd2c4689483be8a1709b42854add849207bc1094ad7a09e2d82551c46b099d295631691e694a714cc1d245178f1e145a527c597049607bc10b4a3f84f255dc9798a32941b07c40fb89ba93f31e4459f49ed9e1a523a4d3d2ff0bb6029c1c0953e8a974adc1e1905323450efe1df8ba88a9317141a485492941149e319854b0a4d22ce31488b2933f182c320487d8c4a18b455c450d8832134a285cf0b134e3eaa19bc5930c1614a43139591133e1f8c3f0879d0f4a1e3c286850b0baa523c32081c7066e101c43e49eb9f723edc2268e5c8377171c0dd851e8f7f428455142798f1e183c2c8853304f21efa4e5d02b2a0926662d38998938f108c220442789b6109c3e149b7867e01e23f2c6c90fca49124ccc3311331269e085926693331884a15497da8860aba4add4e9281525467e18e63089a3f1a4a1c369287d24d62e380c18b2a0302423c403108d0ebe19f83ae859b09a4166492984d2183c3389540924f45b433f85a107492436294899e91f30ffc2ae48d3819e50fa461d1ef23f5193632688d28a4f06dc0ec419d8a4e067479681cd1eb919363268f9106123d9a441c1c903a63d120c7c18f25291ea60e980cd0cc5086e1b9821b0f5106760ea819c91035524862485990b23b9a43ac931253520fe0c6883e90df10fc1ba920490db0de43d4465387ce009c947464d860e0c147ad46078ca6193430348599d4a058c6cf4807884a201a165c61304d20b2a42ac31b269521262128387265d193e07995448c93193c324860685e70bcc4e74203a60a080a41fc83f0481023e048808f0f5520e631292e10c8520562d8905b09011e36338878c8fd3059c6db47258b2616c439247af8c2617423d3c5a10e491e8682486c5109517de2fb85fd0cbd1e2630d92008eff0e1c8c390ac8ecf0bb450447178d92120236bc6d724a51bde39591412a36410a379c62504d2547c8194135826a43da373ce751d0e142472046d78e521c84a3c46b1a1c64f12357c04b00a20fd22ffc1bd005d17e63f4904289db1644989445b9ada116c73f81671b8912368ed89d487330e646b48e2f02da3a3a1ccc3991aae059c70e439982c605846a141d18afe1dfc2768169167906760e881d71186067478d414982921232074c39901d255fa088d2970dd21bcc08845df81aa21522e8c5b1121916e6302886e892b0d6c24a45899a7a358a056c0d5015915fe09b87a68af316644be45558946544210cc59704310e8e2ca83a28aa318bc85b454789461bda29ac4b328d5044608b8110851f18e4147452783a62cb228ac595294914462da946e89ff187490344ef8c1a1b5a1d7c5b9075d13a60688526892b035424a44738c2614420ffc67703fd11c60bc852315a1116e0b4816b1a8d10462088f6e88271ebc1634411a8be) (ReplayFast.packedGroup 6 0x2efc2538fe8859316c410782130a6e094c56282ed05ea531c12e84ab1ecd084e3169163093a1094845420f84a6083c29b8ab905ea0bb4a63825d094a3d9a107cab116b2216c3c88b52837711ac22f82c9037616c417582e30b2e094c0f8854f074608e497f928900661c243d8809106160c3c109859b0bb6073c068812501561b7c37188b5254e1d8c02294a3079e0e1c107890685d716c43798a0713fa0b8431691b683770b240d086b508d6117c0dd8865144d06ee23581a10d6a0b240dd831311f60baa189c1f104a60b8c22f872b0e521c3c3c7831310e240d45b143138cd22e7a0ddc1f104a60b8c23581a1098a12ec35a82c9037613248d4831311f62dcc5c58b21084a0e14175872b0e5a1c3c3d286c9285e157405383ab2a9611fa194c1f105c640c2189c1f104a6165c17185212122064c109870920ba456c175c1f105c640c45c541bb8c3e0bac171859704a607c419485fd086210e49cc83bb0b4a50ac26f94c1235a06ec0c9852111ca0c4c10943bb8c3e0bac0f8825305c619c422f84ef08250ca630f82eb03e2094c171867107760ca4209cb8b169e2e7c1c385b30ff90ca60f8859708be104c54b832909df13bca5e860f0f721ef4a008b94882719c44388b7f167e2c4c5b1849b070e16cc20182690c1e10943148cc30db10eee0f88671077623ec5c58b4f06f60e1c5a785b30b2e2c845e095711986508a175c45f144e28044fa94bd0c1e473427782eb143a0e942d288868593068435a84bb0c3e11a4235845f21ba4e4c8d995330af60e0409b82df1216104c1648a270f362802164c1f104a6165c16f82c90e561c3c3d28213032613fc350888711c9104e2d885670e1a104c2cec4ab095a27a20d0c61f08d6117c8ca91970d1a1a2c16f82f50af6167421790dd20c24e7ca858499097204dc54b9529064200b40d086d7114e1aa4459841384d2104a459c6cd08be289c4598a00914f229c47f8ae50f22275247fd26b13a22efc8df46d783f21b5c5708aa9056e183c2de8ba88daf07e447f90d50dad23fe37981f88b3b187c345868d05ea0b7c8cb919508d616722a5c6f3159913be338845f04d21e442a584ef14011aa61d2825329c62e7c1d18b0e8b3b163c2ba845f0b3a160435483a5114e23ec5cf940316f523ee12994e2914f2b3c56985378c1e16c429b46a988be1aa426b858f114e2b9454d8ac513a221f4252838504a62d0ca0b835f14722336a4c8178914f1e449fc89d48d531aa4438c45f27f2229c432c54b140205043cdc6290f351aa63668a270c6f500c503458183f2160430685f903f21bcca068a228bf307e455b8ae1056e14c4316920f0edd1676003858109ae18e43e481890d5212642ce8ac3139e28dc4668aa88b3b19c4506859d16062ccc4b68a69140a0e0c2e087fc8b3b484450681412062409439584250e1e27eca058a5e8b032de456683a516c2050424f81f1084a40941c28b0c8a9728140038a0a89df109431484ee8a6f0adc5d44497870e20521fcc8ad032613fa165c2fd01aa4d8c6814203a352106410191970a960fe424c82cb09aa117c23588fb2446125c29b8a79150e1e445454537a9f62ef2286c25d25a10b2e1fc84bd0a1a10fc19081550932080c8cb854b23520b2c9118537092d0fe6286936307f1152e28693630a69143610184190a960f0c1909197235241842868a8514ee29b45318a8d137e17e4a82454b883212cc984854a8a1b10641e1832128ba163c101825d2352418424b853709321434452933905e218dc53882531f1211dc74f4537a09a1f8c3ed91412056410c53c8a732ade296a24bd1a920c223fa165c25d137e45fc1768f6884f340aca144203a35241842c0827904ba219453b8a6d10e22a14531917f0b3a10941658893151a16c424e862d2a0a1fc43f787f506be45043d287650e76148429b85230bb629fc2e285490c66528417681952086080c1878459092e3c8a165c2cb147622a435d4865859646a483091c5288e1ad419090eb146e219451e42798b0209e435a89be84f326d48d490611376270413c8b2a90cb28c4517849d10c909e64d9862d084a19bca8287f10fde45041d28279137921965198865147126d62c091c5137d16068d490610832160444989dd244623fe4da89bb074a27044d988ff0c2216c45e149dd85e227745398a8714be2f448b649dd88d6184c50789dd02fa126455149dd85e2186c8f890c70ba21f8c1588a7922821e9498c8a81246218cca45463794ce29a45378a590c2216c452a45818cf60b2c8d4906108320e3435d84b30a6a2b2c31b858113ba0bc44da45818cf61aec259858111fe2844538c49f14bd284600384cf0c2605f4507c2f123e2094c86446378a6a10649b183c28b03097433d86bb0966172482986370e3a46749b18581266a26b22c0c67b142208221fcd1a908320e3433e83f9114a41c42c08585141e5122173c2e729a229ec2998a7c91f729dc5428a8924d62a323dcc6f3056e29e492388fa85d7270437989bc85cf29d45388a72859746a4830841905960bac0f88a8314ee29b454287b905ce224c29a8a8926c60f0c1908f3122061e2a541c2eb0586418420c893d232e4fc405386b505be09741808a8314de491c0a081531d312a0ea01854f14d11ee65368a8d02820b9c8c4898514c50bae16582eb174626fa175c2cb20c2)) (q (ReplayFast.packedGroup 6 0x2432039c25304a226bc0dd89e728c208244e18073249e23bc0d289df00b608fc0a589da847f154425989d68413094c0dd89e704a226bca30849905fe1f2431c85cb048e082492987ff028207b42b5857113b64b54121823f29c2277c05a81a500b6275c19f93e52111082612981bb13ce438c3f392a30d6a27920ddc05b04a608244eb90a10fda1b140dd420984a641840dd89db13961f6a0ddc03f2546279201fc05b0c5a06ec17a8209212e1fc43fa873b0a02216c17a94c70f4a409c164857504a6166c176803f061618eca3883dc85d352c4028834a8593278c1d2941d135d08260dd805b0c5a0bd428081f9056e531c5238de313c106ee10481ba84ef16c42cb82e303e2153c12991fb115a0c2c2ed830f039e0da409284e88413016c316820904ee55d458683a529fe425a13bc61704d20b8402d862d29a61e3421184250592278413b89da85931bdc9f3427780b618b42d88785026e1ae440742098c5a187c10481c18de6117c0e042098c5a278c9f3949b21c62bb43fa8699093212748d98b04838309a4170860f138e17c20ddc05b037628ac0e08a9b29da270a0e0c62d2aea2a5454c89c312b6425a0ddc05b0c5a06ec54d860f056e07040bc90bd0fde1e3ca478a988383016c31681bb15362a6415b860f293222320ddd575152a2a644e1810704a6505c466835e80b706ec57e805b0d722bec57c81c115fe4cfc3f7878f0e42189430782b72aee00ec2908af52122216c0c988b71521016e104805b0376531c57e420983762bf4548820915f646544ec940d15e90826548863504d206ec57e8617232a0b244ec405b95f209dc548820900b62bea13bca4103822bfc0dd8afd05ea14044ec94ed15f508260e08aff2a1a27620e0c1c1152206ec57e950b15e619bc35a82fb24761f240c489d915f244442d68a4115d2536c2cb8af703de0e1c36584d90ae507060dd8afd2a162bcc35a88ab0f9206245208ae904ee08220ddc2f115f62be42c9820f152209a4174861305b62bfc33d81bb0b96476c2b081c085e32be41788ae90b66083c548826905d20b6c57f88af116222ac19b93bf15ee1f843ed872120ba51e492982c5032605040f6941900262bca178caf90b26083c54882db15fe12cc91694611481083e57c82db15fe0bbc178820f15f50bc695187e10f1e184c15b948f15ee23bc9f58a4085b72be41788a9105b61ebc25284ad15e62e5c57442f195f2164c172940315e60bc42f085eb0ba2476c256813729122ba2178caf90b6211ca16dc2f113b10b261fe8af480b70b0c0dd8a4115f2185c12882c915fe1acc00382db00b50b2612886350c2e1ae4164858f0d150b2630b82770b6a07dc944869706161ec41588661262106ee5488a4115fa06ec57a8599245906ee57e8a41152206ec57d8921275106ee5208921059206ec16dc2b127a90b26172852115f24e343d990490d8a15320ddc6192ad60b240dd8afe8593001c57c427785c62762107c6b70f92290410784b12a162be44048afd10562a42107c6b70f9229044498ae9017222ac57982091522496417d91b51b45082625183870b8202e491e81f70282454c2a3872b0e5a409406b907d0eaa1be4216822d0aaa482c0bd81c706b604644e241c182822bca0ddc5bf0f4e27620d0c425093e1cf20adc9ef049229420acc2690c260ba493093be80fb068435a846b08be01f40fc815902b60bd40dd8ae116de18a481982690f9a412497a41bb82b60bd4235807d03f2068435a845f0c4a06ec55b860f20661f2c81590a1155241842fc41bb88d601f40fc845f0de5056e0ac846b00fa07e40d086b5099212ec22f93f1268254cc0ad81c10a9618340dd85f88383117c57081bb85c616020add0270afa54cc9a093f1298e09b412e82db0a6219349999359134208220acc46b00fa07e40d086b5099212ec22f89fb1446056ca998a05084a12740ac415b85ea1bcc4e74159a7e227841c2876f0eea056203ec1a10d6a12ec262846b08be06ec03e815b05ea216c8139533020e0e940e08a2714020adc30785330c5219143e987a5298e4c444e041c18afa15ec2ba885b074a16c40e083f3066a4fe4503821313f9070617a826d0b3a0b6c9358137140e27f424b89f082b7275429b89d080fb06ec0d086b5099212ec262846d08d6117c129820f00fa2b9455e82ed056e183c31486450163457c3ea407d84a60bd442d93f1204e54cc164807d04ee100c04b8f8121ee0c6203ec57b0aea22941f9927d0466056c03e88110c0643dc8a6839f191a0704058890485932c4c3c88b2084ef27e45a7420f8376068435a84bb098a11ac22f82c9066a09dc17a885b204e54cc2ba857b041e0fcc31683130fde5364a8294c716550c4e31682f504a61e3c176903306f63d9c175d4c704b909de16483350376068425d846b08be09dc8fa820f0cfa0bac3f887ef0f4a1e3c2cd85212252165c12985b10f4a176c43e83350cda0c4c81983cd2aba2b3c7858ff314710baea8287be84ef11ac0dd887d05920cd40d084c90976131422f82eb20c20fd4107927d212e1fbc3b2878f20662a6c5628385093a2054872816104ed0bae43e85b105d6425a189caab0f222a92175c2530b2e1fc43f787a50f1e176c8198bbe859306ec0d084bb098a187c234846b08be0b248fa93932366052c18f82eb0a6e2ae2175c5371556) (ReplayFast.packedGroup 6 0x25f4a3082b724a641743998542869f16fc55a433b954e17ec196c5b30706100c1ef4313895a16f405c8312864f13e43e342fda63a123c3f242cb8e561fc493a427d870e09f2146c46d087d0a062d8859704a607c411c82e30a9e1ec44d3427d85ca050417f87db246e564439685e30e2d09de77283511cc908ee9f89341066507160e981d70bad06d67778a571d4d06ce7608d8502c63a620cfc2f5278d063e1d5918282e307bc178416b8c4a070208cc07b234903a62d882772151023e1c2881480bf34c4074805f011e366c0288db5009a35340798a1315b20b3c0628dc3089e0d743b640e980a236d40478d9b02a235740268d4d01d234c202fc08f1b3601446da804d1a9a017c0a88d311aba03a60b78dcb098212f46df8dc306b6113c9b8405f809a35346b98119058601b4035806f00e2284c0748ad903020fc42418d31006a017c6ca80511b6a013c6c0804d1a9a01b40378be7267a0a345ef82c10c7a181c32a8dcd1b86072c22794b2819345fc00640ad89ce11ec084408f803e01bc04782811a61017e00f806f00be023e0cd8d7880bf09fc698404784c60032013c0c9006645449d9400d9ee200340478e4d052637e40908f5e801b009c0068f85097a3e2c2638f83011e39347c48c892b323a7c6fc8035265600a401181011ee205c414d829f0526363c7a288831ebe53cc02383cb04fa09fc7b48f2902aa4a546818f8d075606444a1400d9bf2009c006845f011e3934026805f1f16133436e8f8d06d603b40478e4d2b323a7c9b8844b1efa0dbc096932b00560a6443a405f811e39340068035191213043008f8306ce05ac74f92b101ea1ba437580ad0dfe340c149932b00520a5c7a2804700be1b54a8181c51f1a4a54794405f9e8a322402f82cb05fa0874196928b274a23ac0d983ed1e52063c521416b811e3934127800d9ebe00349588e9f004e09f40a88f68801b009c7af800d1a06055413e8f68801b1bc43b88323015a3e341be808f1c9a0034765896f03ca09fc79440ad8dde1b8422f8f89011e39347c184d5075604ac38c8b26811f009c6fc80ad1d3e3e2408b80fb011e3e0c08486ef0dc205ac7c284cd06ce1db42278f7d033e3ddc1d387191a0603949d282fd07f20c9a0cfd36902da363a0b5c0ad1d3e12f44c940ad9bf23e240478f83015a363c08b80f302d502b60478f83029e4f0c68183cb032237e408b80f3015a3df41ad8f8902cb0eac20794b7021102b606f8df901e6045c047814f1a064f0c0b2819f1eee01141f780ad03223e0c26681330d5604240e1833b0dde43a41b48f8c815b340c7c183a11f12042437786f102a21b843988f690e8202b20cfcdf901e6045c0478f83033e053c68180011f11067e1e593c31b1e3e240b5c16b025f4a449d9408f8982131c7c58f85025e3ddc1b1808e82d7053c681412f89823e2c2638f85191204bc18b8df902de244474f836b1f1a0ee41a780a302e60f9c6c7412f89823e2c2638f851efa0d74047c9111bf1009e765800d9f12009c7268df901e6067c681816b056205f44cd81691f16280c9ec8f83025e02742168c871906057c16f830b0e720eac00693f50eba1bbc20784170dc216cc05680ab0b2e023a0cfc0271c9a05a47c5817d13363dc45018c8901ba4f6c9b1936b047637e47be89a107420edc1fd416b804e39340b48f8b02fa266c5018df901e63d7c9ec8f83025e02742168045056655120b2c0351bf104be1ad83611efa4da47bb4027825e009c7c5816b02ca363c74f8f7101fa0a4c0be8961059e06d449790dd236610fc21791f522ee01fc3a5402782fa009c7c1819f27b24d440ab419f825e3e140138f83083e067c089812d1bf24cf46c780cb1ee20a7c44183fc883f0d8c1ae8f771efa104e18b83e287fb3d7c01a83fd030f0adc8924027833e044c096812f1f0a0ff40be8367030e009c016841f267a363c0b18e9f1ee20a7c4418412883f03640968df9006a01ec1fe817d017a02fc1f7841f053e01da20fcf7d00923c2c10e8f8506ce02040418f4511061b4438281b311d6290c79493430ab213ec27a94aa830f3dc40978f8506ce03640cf8113025a3d7c6fc803500f6020402683fd02fa0a7c7a28883008e1b4438281871b1e058c74f8413883e03646fc80350da61b7c5228d02830f37e40c3802504fe066c7944187817a00bc10e8186833f04bc7c283fd004603f474f81631b1e3dc4216841307d20fbc7c18f7d06ce012414982a11ebe37e4078802919122f7431086d50386067c43c441381fa3a7c0b18d8f02fa008c09780bf01c61352097c3fd082604bc7b88f5f26fe4b4c74f802b004603c414f81631bf23d144418d8f008e10b4234928b017e4e6468180e31efa3e0c1ad84e907563e22234c3e907de3e0c7be835b0cc510b606380d9017e0fa47c1412f825e3e2c0b28b2688270a4c7b843fd823e37e21fcc06d0102020c0c24327822e03cc12d810903861bbc378892d06da1d0c3b88f8d1eee0c9c29d913487e707ac49643dd9316394a1e7c7531a910f363f48e76877723dc48e876912810e7e252817486f7382466c8e0b092a34ba1a5c25304150cde24f8b0a863f14a42918ace8577207415d830c863352d447a431387be1d54aab4277874609da17fd05d0282168c39e42f18b2e094c38787a507f10b262ca947c847f4d041d242098b5e))) (q (q (ReplayFast.packedGroup 6 0x263c294891a82e701bc0348507001e01c42ac84c30976012c02690cf0d4e12cc258817311ee07e41dd827729a2100c4af9129119105ce037850700e2156400e801b003e0084305817316d624e448b95630ed22304a68912912b105ce30585af0a5205cc028804b009a3f44776891f1a96113c6d94173a652204a034c069001e12640b986b70d720c141e8897112f6244c1ecd57915810f46028804f089218cc28f851d0b8a148447888fd109e4e3484d93e2860b014402789031302171490b417380d2003c028804f02e639e4182837b12050c160078051009e0c141ec88f7133a07e42e285b107a2146a1ecc051009e007400d801f00420f641bd8b6a87b31264a8387f10f4a007c03783d911fa0fd429085331052239a1fac59b10190f66028804f06f7171493843059cf2433a0b9c49911da25c44ba84b313021894a8387ef0f1e05cc867897a82e70f64abb4069801e0dec18286b700d205ca182c49913020c144ba86b912f625c41e9c2ef0f5d0c164c0849904561fb436283d3060a0f6631e801f00de25c4299895307af169430e943687a7126411587ef0f1e1894abb430592f6182c182437b80a2013c938800f00de12641bd8e790d760f4c038855b00da0b0442d85c706021f421e9c051009e51fa1e8c1f900de01c4290855b10b620d444e83cf84721ec42cd437b9cf2014402786b9089218cc28e85210cb20dec4d5899704be21da1bdc04f009a0aac136869b0fda4124362837b11464de4439437ba546245c4108894860b47c441241739cf2244a062c04d10860adc1298e4280d3130c24c806d00d6012c026806f00e239e435386b5096213c44bd897112ea24cc33586290d220e1c8c98425026e22ec99b91290ef21ddc59e8952801f01b4028804b009a01bc1fa80c51cf21adc182800f12e225d4034848712260b0449982b70936009e1ee8e54801f012c02883f5018a0c14036806b00de01c435b84f1009e01041bd8173089611a46d88f4d1fd2072c1e78fef023a059c0b686851d5a053c00780271a2d0f3e025805107ea0314182806d00d601bc03886b709e205cc22584691b6213243ab8efa82e701b4035806f018a01c435b84f1009601441fa830506f605cc062804b00a20fd418284a9009601441fa80c5060a01b4035806f00e21adc27883cf07a636cc48b852912390f3e028804f0096107c6be85091b590dee028804f009601341fb837b07b20f4c6a2437b80a2012c0268e6f07ae350a182c06d00d601bc03886b709e239e4028804d11da23c447b852900d2237416082b707ba395a062c3d1018a1004239837b1256128482b82db079e1a142678aa308be2474305862504561fbc3f6878f0d8a191432085212252243c182916c879f0144025892b094216f40be94250fda1fd474690490d8a1cec91f887f05f2214c87a881286f703141e8840100a211cc025804d09360f3c007848f0d760bbc2358aa308a63fbc227837a8803012c028804d08e626ac25083cf124a12841c380510096013485084250fda42c4240857f02da13246e040c587a211cc028804f0096013406289ab129243742438583099212b43428925079e059c6d89271045f0cfc4bd40c587a211cc3358051009e012c02680c5129e1fec48490a10c5a129c3f787ed079e4124362810d0802221420284cf0d0a117c235822f02ce25045f18d7f1b62182c400845126e6062c3e144058096014402684a7079e13247f7844f1d1a36c417c80b910ad10064258818818b0f4423991f5090e132423580c50fc21f6c3c7902b08be0144020804b009a47fc46c892b134618a4254847f0c1619144cf83cf0d0a100420281d70c9e45c2062d3930296121c062846b23ea122446c92e5134512269c9848700a2012c1fa84e508f5121e21791f5004201c4902447f8096014402683cf1b763fa43ab844f2ad23fba23dc13702961c9c0624473809601441fa890311fa11cc470939309ca04dc0a5872710f511ce025805107ea240c47888dd2a0a1fb4362883088d3013c02585091afe0f547a7444b80a2012c7fc8dc907aa401a224c63312c510b62d2861d003e01bca1b441f80a2012c7f583d91b790f4635c86b500fa0f421fcc3f91ef50f46025805107ea133c1e884e509c2240a1e8c17d00a2013402583f507a2245c49588dd123a18943b783cf0fde1fd43c7873b083e498c6dd890f02da4d040a88eb0883f0adc5e9957687a3107c025805107ea007400d801f004201344cb8b6b21423fbc1e787ed0892113c8588db11fd205b41e8861f09020ab449c441f82fa012c02883f5083e240c47b842d05be0adc51a442d80a201349a08453111e239a20fc06b00a2012c026806f00e2003c7f783cf089e3fa4201837b2682156c7fc85d304ca3dea1bdc0511fd2012c6d8811d02aa0dec68b80f3025d103e124881a87330144025804d0731011e035806f043a094402343fd8c3e0ab21fdc6310d66492a007c00f20050fe66c583d51f010cee05c833a87db0974923800c87bf2cb452f43b982a60f1a004c38d2252002482743b784ba00321b7c7b329750d462588489090e160c2fe9306802b12c458c86ad096225f435b906123ea00545a68b1f15c607e42ca840328c22a2438a94ba802b12c48fa906112fa0d4456f8aad153a0adc2ca840328c228eca5d825100290d462589393026e) (ReplayFast.packedGroup 6 0xffc028804f0c260bbc1f291e70d3e42fc128862d0a42244c9ef8852803b006c013800307fe01f400e801f0042201444e889504a6165c2d88795267d008630f801d004e000c1ff816b03f220d42d882390f62424a00fc61f004201c417a93c7047610f200ec07d0d7205ca00dc01b00be011c001807d00d601c426881510d1e463c0cd401b80d2006c492801d004e007c48b88dd09420f4a00fc01d026e009c484814b09ca062200ec0270006106449280c5091e0b6a00dc069026e009c001804d0296006c20c801d1292263c04788d0803b009c00e83d912710076013848f2a2a23043ed92a2803701340a58137004e1a4c00e801b003e008404b814d041a2384a8a87db25462daa106c02721421fc43d2820d004e16f400183ff0ac60e1c49c85db04a62062106c02721421fb4858800307fe014499b85e7062624cc7858856829b1a4c04b8949109223f2026c0270c5a04dc0a6820d009a228c47e94f90fda41248fd883c809b017c01384e5026e1a4c0018051009a1c9c23d887b21421fc43ce820f06023c2c0bc83d7122a1fac19f85211ff639cc26581671e29083e028804d1f96399c2278fce841b41840a6c06d00d601bc03883f080bf000c25c84bf026e0084038814d0296120c2578baf000612e426084bf0932009c3498051009601340c48ad900be3bfc18081671e1639d41068727111221ea106c22f11f9062643f8727124905360348003098212fc036806b00960134037807107e243340a68ad9059e06244848925091e083a0c4c04d000612fc260804b0062017c56c84b900d601440378eff02ce0c1c72682f904c5053600180270d26106425b406980d2000c26080690006012c02684bf10d501a6025804d08b6009c00184c7099601a480984a509ca0316830890880d3014402684ab1cfe3fd4227900c808f000c262806d009e013403786b905824aec86882aa804f000c025804d008e12fc2658027018a116a013c069008e000c25f814d00d2000c4cb8419120616cc02384c5097e0ffc01391c51356184c9e88842804f24ac24d89a300a20134495806d00de0b0415b8026818b01a40238003097e014402684c5125601b4035806f11b206244a7848f13561ae44d189970582099415b83dd01890626001806b00e24184210414da3ea253a034c047000612fc0358051009601c403484b523ea1082034c04700d2000c25f84cb003a006c025804d029a0742023c04700d6007400d801f0042012c03782650f920624182886907322daa0ddc2ef05c2228a0cdc20d084105ce028804f004201bc0389551232a2ebc2ba83c90bed02ce025804d10e6103c41e40478426265a001c003008e05cc035806f033602cc1328213001a200c036806b00de01c41778613072e1742059c17300d6006c010806f00e209940598213001a094c0dd883d232a0ccc1d6419b8006011c0b9806b00de066c132800d04a6465c41e419b8006011c0b9819b042701ac03782651086076e129800c8337000c0238173033601ac028804b00de0994006880304a62dc4406419b80a2012c0ed849907a505ce0b9898f00d60144027801f009601bc02f919504ca20b40cd8959001a06541248f3b1e7a21a41ea88b911e105ce4cb817311e21abc48b942907761fb20b9c997122e42843f686c5209a20b208ec3930fe1011e001804707ea01a40b94047823a007400d801f00422dac0038e79023a23b4010801f003600745b5804711ee14a403780710ab22374028804f009a3ff47a8844f0dcd011e08e801d0036007c010821316d61f24023884e842701a473c83f509620fdc48b891310fe242426c821320d2163c2c9955112490fde03483f50962012c1fb839904250fde73c8179126610943e4898710c10fd6028804b03b50f5e028804b10bd084e034821307ae214a109c06904260f5e0b991a0842718c4434800704261da442b84b109990f4617a850080d318e417d8068873302e402f430590060032109c5210a46197c30c885c82e7012c02f806d00d60144026806f00e212c41f88b4107aa39d40b68eae823b12cc357406984da44c2007d12912c9000e007806902e6000c10981f9023a084c007806902e6000c24c91010fde1e3c4c78507003e01bc15b91c107ae2562109c11d001e01a40b98003093244043f7878f0c56084c294957684272674283801f00de084c1eb895e8427505c41a411d801e01a40b9800321e101064be90368007126488087ed0a0e130c00e801b003e008431e86b900060c144c783bb16d6010449c8917067e0e6409b814b0e4e2252020c63d22021fbc3b287f10f3a1d542db862b00820e1c48b889f084a0cfc84485e7042611741f081cb06d20474067912487771b148588499095e24e448b91851182469c4ac87b710590c1624c91010fe21e9418283bb0b3620f21ddc5210a46259430c83bb11a224941e8884711f90f46028801f009601bc42694348777148c9798964860b1264abc910082e701a4007849902e61adc35c89971356164c49592a30c261f8c3aa879d0f4a0eec4b583050a4244a446c9191129e12bc4db8902860b4a8c3f187a50f3a164c2d78051009e012c12f87eb06090eee2d78051009e012c46293310a460c1643b89030bae091c45c4173801e01a42838173060a265c4d5842d1086505c4b543058a0e1ad425984b1133a)) (q (ReplayFast.packedGroup 6 0x16460981611849007e02c8c13008a015426e84db003e309407d8063178e00cc04686bd0dd24a345fb406397ee018c6518ca501ca0164609801f184a03ec022805509ba136c01a810900221bc40448731097a32a49cd8a1481270164609804500aa137407d803509b600440498bd902121ba43a3808909b205bc65494f3274a04d61e583471935007e14b80631946019464c8ca500b2304c5fb80f302660ddc64f804500aa137426c80d5025e04245ec86e901be4ce437f801f043a070c0d786d518ca0da44368cac80c70164609806301e62fda031c1b1186e0a6464f836700b2304c02284dd09b604d414d8c2502ca2f64031876b0d7a022c14b4165993e06c461b8135053630945fb8055029e4f0c5e383cb194a03541b3816485372fdc1b39370853300d45fb4135836230dc64f8059182604d45ec816d184a329402a8bf7025e0a5e0a78bc6826b0164609844d026a32a20d8cc9f06ce01646098bf7036205a465441b180b2304c079816717b21db409ac06519320164609844f26d2326a032c1351946135c26d80650f2504d603284db09ae0c9409a8c9f036230dc09980ed17ee0d941ac8cad1936000c6838c8b04fe31420d8c1350246327a09ac06509b6135c52e412380b2304c0b0816702d230945ec93d91951047e0b38bd880cb1d14378805918264a5c5fb406380aa118a02cc0590526325a02cc05918ca018c65184dd09b2322c0e481b10e021cfc032811f19310196645805918ca072426e84d903622fdc13f8c5100c6328c38387a300ca1fdc656411f89b6135c3c9406589b2135c31f81d706d61502031c063186e2fdc26e84d9023e0a5c632806503621c0437593f501e24b4a08fc11f00c630dc5fb84dd09b2322c091805918ca06c438086eb01364dfc6124123976e07240eb81cf18ca32b4628829d05460c9a08fc10125a501960e38c73026a32ba031cbb700ca1d140318c99087610e414d8c9680cb2fdc37880652b323092032c0552519018e26d84d714ba131c64f4059853e325a02ac055186e047c5fb405580aa328c0918bf680ab0154609811717ed015602c805500c6137426d84d900ca2f6499580f101fa30945fb809302421afc6458701052e06c4632406581be4cac0328063022a137426d84d90056008c23280bf043a2fdc1e5812119160a5c14c8c65035e1c1c3a4834319360dc41f98874863b00ac9b641db83b623d2183c523075d0c162e6858c860747fc83d94da85cf0bbcabb91c9206d0b6e3148a0085b30e241c586bc802300449b242cf893e4412160c07d07f90af61909042855710cc13a87c684c74eec5cd4241840e051c16c423b8d624f9a0c7c5950c864c4c3e987cd0ad61c3c3d290b1042e063c2ae422f968e2b0a005c441001610fa115c5250a522b320edc71b0edd01060208a3d045628c451b81db0d6a28ec02e8a2f084a19bc31482ef25460bf43f187e1145645043c78a3e845701740208a3d2a1628ec4be84b1145e18a483090dd23ea28b42bd858b145640dc3f0878f2aee148451b81df0a6605e4519831d0c420cbc27e404180ba0adc3078a2f045e28c48308041145a559c51584a7107246c45198533146d01061178a3100ba28bc314842f20c228b4253822b0fde1fb43c786c52066117c8628041147508be51b822f040626b2117ca2f093a017434982b70c1e18a431e8845146e1aec2d8950515b61fc43f785210a6614fc29e87a50e421e3c5199033212211840c99129268228ac16f859505160a1407b86d50816095c2ed420384a60eda0edc9ad04ba076c51b405d94720174180823b00ba28f41018a3b145a12b4117869a8407017451e8a2f040628eca14822f8fda1b149518a368407017451e8a2f09560c0411784af00ba28f451784ab060228c41018a2b047628ec84c942884771ae451b850d135908be35c8fd480bb01744498a2c80bb451c02e81eb0a4228dc00386b7079623a45188a2f045e28ac3c493ff0ed205e42e1911908de444414883c8845f23a45188a2f093628dc1178a3b0b26451c2908bcf230908be8a38a37000e1adc8e28577232a13541be8880844b187c0b5421384a20b9a107c5950b222c020ddc193037505c616f817083eb48342aa80b9080e07d49b98224841b05fc88b831083ff16c41e741df8b26182c921833f0f3242344f686c50f6a56441819450837709a41709593116d066e309859f101506661b3836b1fd50626128800c8007000c2fa41858006110a0b9c003117905260018148829b000c0ef40c580061772059c0030309029600187ba8027000c009408780061f62038c003065501be001898280db000c4bf406b80061072034c00303fd017e001843680a3000c4bc404f80064df2026c00312d1012e00180a4808f000c4ae402f80060af2013c00312990086001802e803f000c043401d8c3655aa00dd32326ed003e2d881988007006c00e80270006263c41089168007007400d82c30376007c01380210006438c3fa90970c5a2492001c0270b62000c1ff806b00a2013c025807126f21ffc43981ed0aca54b42ed8521048e4f7c120897b0b9a148c0078420804301b4035806f00e21ecc3d2904905964de41cb88728037007400d800300d601bc1328021003e228c41e8253001a493c26580b28043009c00e898f105a245ca7d9428803f164c01385b10006) (ReplayFast.packedGroup 6 0x27bc05c84a31b410376aad92f714e5036ea3088a9236903566c881671ca1034e4f7922f14a101660c680592961034605c8aa8819f148418f8bc880cf07b433981f103de2a6c02e8aab0b52019a065c2dd02a60b52064c61b0c9618d43248664818f14cc27640bda6ae02ee8ca9197110102b626184c10cce138c55981f8814b2a3405c8b50813b47d45dc40998992193204bc855087d025631a879e81272d1c298408d84da0292045c4ab00b5013606d80d31a3500ee80a90051fee3a0480783451a3d00be01d8627005e2d7404b84990a62022c0268b5905de40ea045c03b0c4e2d7404b849916aa18ac049805b011a19f2026c5490a4e02cc268804d09a500ee298803b238a016c5ae808907460f44558403b96b22d7499f87ef0f1e189404b82b70c1e55dc01d948f0a422d4c5aa9091031a4a62017c67b16ba14c42d8808b00b6025c24c86bb012618ac5aa85490a4e02cc30d846b099e0bbc1ff841b0d3e00bc58b40938b62066a045c499012e19f45ae8531083202342e2808b289e29649b180b5127a189c04491a903de2d4c9e6861104c1023619a8b5520a649bc87785230b4e2d4a045c8ef0a622ac45ae80890e4a0a042d48b5a8113022425284ab13ed0226505849f1401019e1c6830480cb3c04015894b0799018e904933680c30b3c3bc877d21c627aa02bc7c904ba032202ac2f712fa0002029c51f27fe1462027c4a304f900d616883de806315f402a402b86ba0662011c6790555000e17c850a8003008c731800300023b8c04c89188003000c06380011f86008c731802b12a2113c7dd80311b364dac9d2815c80630004011802b12a203b4001c0030057008c73181111bfd000e0008fc30046398c6ff80f3022e01144a8844f1f76042437780032702342c0158fbe8007008c7318dff01e6045c08486f10ee21bbc3b080011f86113c7dd895100ce119c31e80311dc6000c7c994f10392086c7a5400380ce070c09880031f92075429f8f6901d60db42608fb51f7e2eec7e240038262008c7318dff01e6045c00183731f7e209c0278d9b1a1e04bc7e2403182fa00047e180231cc6113c7dd8951006205841f78ea31f62015c8da400180023b8c02980231cc637fc022803102c23a8c7d88603001a018c32780011dc6008c73181611d4601847df81691f8e00c41ad83611f764da47da40018046398c6ff8117006a011409984c7097a3efc7e38fc5299a05bc06f8ea31f624ce40a793c30c0608f468783cb001a3d2c06a83ab0002071ca1f8fb506b60da47dd8fc921da341c7c9827f1e65018e0e381d31e960a447c940619dc6008c731803102d24f647e3405795d608f402b800c80970eac06885df25fa1d7412a84168057104c7da4023809600ac0118ee280a703647df80d10196014c68780bb1b35012e015804b09a1014e65880d701a2032c7b48d0f1b3649f49af83b5077a08c2015c0531f86012c7e395991d464cac01581011bfe01847e292b10de21cc443783a11429018602580530999015e0e38f4a80a73f14acc8ea3098e3efc658932b01e203fc0298fb517aa0a847d840539bfe012c7e38477074e12443c08fb10dda0a4c08481211f25012e02b84bd00ae012c0298d0f01aa0372029c04b00c2014c7dd406180ae04ac9d281131b3600ac067809280a7014c7da8057017a3e4c04e8ea31bfe3f0c7e2812911c60372029c057017a3e4c04e804b1d4637fc07a8fc300a63da495886f10ee204ac2608fbf019e0c8c6cd8fc906f20382029cdff00a601843d480db1b363efc0a283e929e5012e7e1804b1a1e02747518dff01ea02f47c9812900c63eec024835d0daa074c0e7808b1ed23ccc7da80ad2299018e04e8ea301ea015c07280bd1f2604a409593a500ca4cf436a81c303ae24b47e4404b817a3e4c7e18129013a3a8c02b812b00963eec0328113005603c46ff83e31f7e018c1d48fb50112022c36a404b817a3e4c7e1812906ba00cc024804b21d21bbc04e8ea3251a37fa025c09d1d46023405e8f9300ae04ac0e981d701163da47e4809500963efa076c0cf01bb13047df409dab32015a04ac3151f69015e05e80951f763b8c04c8f93024a03747e1806501da0fbc9b4865325163ed47df8d0f013a015c2ef40ed812a3eec06e8fc300ca3b8c04c933d0139037604a8fbb26fe3a8c1b88ee302c64b4c18e8d9a812b3b8c06e8023a6fe3a8c05e8f9302c64b4c6cd8fb100460254184800c81bb3f0c1ae8ee30092026404e80bd85263ec204ecdff013a3f0a045cf93039e022a04ecee3006a3e4c09381871f2607247a5829f1f61022e0458f328133036406880cb1f7e343c9a88d9a80cb0d9c032809387c63efa045cf930392075c7a588231f910226024933d26d23eea032c35d06c63eec18b8fb480c70f0494640598e9e4e0a02ac5850131007e00f8bf700ca328c0318123186e01545e3814f0126309202ac06519462fdc00f8123186e03b40318059182603cc14c804500aa137426d84d9252e0044374808901161d1c5ec83e7026a02fa032c01f098e0272031c01f00ca326402c8063182502760918c3680c711342278ca90826326a00fc063003e057a031c06301f6027464f801f186e036402c8c13008a03745fb8169017a325c654823d046e4dac6328c731936071c1ad864e81f70164609801f023e30da031c01f186e)))) (q (q (q (ReplayFast.packedGroup 6 0x391478e8783008a01d2036c2df26820bb45028a53140d01962578b8d16b618b400684bf097601b430d8b85212e01943fa835f0e761484ab582b10ece0c2a036c053001901962c8859516fa469c583406187f22e74110405380121aea025c141059900f608e834e806318a42129473059d00ae134833680431814137810300d9006e004863d0d76187c00d816b16dd006e30f807d0c52006c010816b055a2e1a010c2e303e218a43388141093e10948fd90250e5215b4134860f0f85006e0e08a2280330b9430586710abe41949bb40158b66424a004c03128c2006435a86b7001219c4015803d05c209a400d85e5002a2a2431480210c1e050424f842512525404163401b800e184c2c9826905c2476c09b814100364e4c535401ba5461f6c82e87ff03f615ac17086130b2609a48ed92f50fce1cec3f08721056e51e4185830d050e07340be809b099e1bbc1ff86fd003614cc0cb403d8056001c10f937902fa1cac39690e3099e1e9436487e707fe4a8ca5d85e5002a158c1678020805707e401e802b002a2db4134860f170a18a419b402b8c1600ac15b922d0e3e167c2cc819315ae016a015d2ad245a167c314860b05ca05f401594870e52438c390878f0fce20743408269056e157c143842501f209ec248403d950a219c4318a5f05ca184c15b87110c521cd43e682bb06160c34abb903301ae07541b5831904b100e61c28060806f50541874009806e0064018946100821ad435b9061001207e456f8ab705e62b0c31482fd0079002683083cb28c2010412885b50012225c571889b15722b1430982ef25464fac12f954f07ca1f9c15a82b306d21ceca1f80d92ab10026a3080410c72519c83085c90cea00e403d8629093e012c2da82510c1e0adca4680c715a2002454e859526261484294817925320a440db92691eb5012ea3080410c72519c8308039093e18a42da82510a6a183c15b948d153a165498985210a5205e494c94b1053e0a440db83491a7602cc76b4039a91a2b1a01bc6b70d6a00640189461008200e449791b5009604dc0298aab157200dc254885106762a6a01bcae3158a2aac55c8387093e00dc951405380ca014c03dd48d15750196a468aac80a7094405c84a904ba362a025c63903f22adc55480d10952368435282b71b260a449ab8053069a436c0bc4039803200c4a3080410d6a1adc9c9803903f22b7c55b8ac315520bcc30986292ac600f654c803d0492273a01ec2b722c20c2c56687370a2e44a201cc0190062518402085b504a2001c35b86b500722b8c5568abb095218a430782b70676031c54e954d15a100e600c803128c201042da82510d6e4e4c3098039112e2b1455582ef25464fac12f83e50fc60ad483e875503e900e600c948d008100de3ed8773266d00c625884b30986006435a87970d4e25f417b815f28764a2c07e8d96805704dc3cb402194da2e24a5e8ac68037164c00d4019805622a400c82b1051e0084351803105f6006415888a1031a00da018c26d249a529c018403785620974524402b91520064158828f00421a8c123802b006309b4926917502324752015c0190d6e0adc2894021a47250cc0a882fb28c2097435a80190562036c046802080330064261923902a250ca00cc01928c20bec00c87dd0d6a00c4015825d004310444b6917f082222641bf848f0946195c29a897302b5006600c924f00621a8c17d8019211e4064015803680331adc17d802b006212ec25f86a300723b3c25980d523aa020c040807b022a494445080211b223e747cc8f9b1eae0d9c68283ab092a012c7cb8f95062e0062010c26d02a6032c99d94f512ae00842224039806200ac17d8ecf1d42058c6c8403180560bec01c803d09661eb48da8030807b036c91c4039a8c200ac92784b3234a01ec01bd1d5051d00c675094551d9d00ae35b935904da22a401580c3234a4932015c6b721f2037435184bf115209b49ac935705f619d4847803705ba081416b82070056055c018844523be26648ec402b85be1adc87c84bf097618e49ac93570d6a19d48de83530552510c300812d007a182408981c302ae03c40538031088a0c8401581b322fe56443f19141030a06b2015c7030d6a1adc0fc81b30a5645fc01a885901a6118401586d51a5500de35b90f905f60374351908f096212fc25d86b5115209b431c935926ae093c223893103ba063408a843f014653d48de803905be054c01b80df23be1c0c1d0833129be07e4122917f006a09dc0328613124e18a420b87e10ebe1e3c36981d52aed028e0de80218c7219d48ef91d9298a13cc27b80a31796041418d802080731adc31c826d05f60374127844703ba069409b90f90d46423c25884bf09321ad445493570cea53d48de82df05a6054c01c80df81be537c4b6917f05fa00d201cc3c3066200e206fc65729bd00e61908039020e037c307943101c219fc588917f023503863f187db22821dcc7988b771672514c5af40df8a26537a06ec6b7247250cc16f813705f618e4454826d26b24d5c3ee8153234a03740c681e3007a0aba06ec6b721f2406c2d685830aea1c74a3086b501ba10444b6897722fe182c2c995910fc61f843d2878f291e0d0423e8657078a0f1c19883ff0426175206ec6b721f2406c2ba93570e3a46f4a3086b503f210444b6917f01be037453d40df8492) (ReplayFast.packedGroup 6 0x1b240188a0080bb23ec02c401f80b200dc00482f5204e163c9f8885b010e007c11f82b7237218345119247138216d416d80c6803f007c15b82ed2372491c12e8f552666098a00fcb372372097412982ed0f22007c7b28c7516fe29e41c285b503de236c81c83ab06dd016601b80090d7207e402c8a2704a60bd442d9027173e15d4a0b8bab237218ec12e919d2775016601b86b9001207e4572805926822e7c3668a2680b31ae401b80090c3e01f402c82ad1715016635c803700122b94513814105be1ae40fc8037001207c48fd872b0e5a1c3c36488bf173e0bc42b482cf16e500de03d86b900ea017444d889700b20f2c0fc80a30b2e094c01b82df0b6202348ff877b0fe21fd48a0870f0f4a1cec849859b2ae2071418783ff06d203645df817f0da61b7c0368acf05e213fc0f981930156084202ec2f5006d016601b82f500b21ae403d81f90146165c1298075006e1a2416f85b1112e2aac04693e30ef601a43f887ef0fea2b143d287650e760ad4159805d2126166c18782f106d215bc059806680b3097435c807b03f2028c1298075006e16c4004867b05ea2aac0208301011a4f8c7b787f100b205c402e40a380ea00dc35c807b05ea274203ac0370d7201ec0fc80750172028c061807b0d72030428981f9006e01d405c86890ce607b42b88be113e202a41c8858d13fa171c40f8a18815301ec35c81f9006e01d405c80c10a26030c34481ed17c227c40fe857104aa095c34382df0b62278c4b384ad23fe0b2c3fa874d0eaa1e9439d80790592145441780a90dbe4a9c0bf82b50619030e03d86b903f200dc03a80b905be18da060c6b900f607e401b80750172030406180a38146425c3f690490ffd030e2d8856501961ec497985d681831ae403d81f9006e01d405c84e70d120b7c06081ed0aa6030c065d02b0146425a061c9e30b2a20cc41785b10e661ec4187830b0bae176c09281c501b2259c3c38be10c5646dc50340c18d7201ec0fc803700ea02e44f1859505be4bfca72838513e2418450340b98d120b7c2d881f104720e8c14082f125121c243d888c70e5603a203ac0370d120b7c35c807b03f216c403a80b903e208e41d182810e1219a458740b980f61ae403a81f9020e00dc16f80a3212e0d7c3f887ed0fea1484105907d20921cec9509495137901d603a80370d121ae403d81f904a6144c1d28a070146425c3f8806904a627f43ce89f1094e4cc450c85c71e1606fc31d83eb0182477c13983b900e5028e31689fc80eb00dc16f9402806f4fc401b406d832a410ca42821080bb2b3c17685b1284a1fc48a0870f0aae2104067805c806f1ae403d9341007e00dc24c806d0146021c03a40a38d7201ec03689fd006e12fc261849903f200fc9a089d1014612bc5038141011d028e1d284d703f24f8c3f887a50eaa041c2d8866d13e2259c0518383065a0b24123851306960e543d580b50b8e03040f68295048501b635c807b03f200dc24c93e30fe21e9401f85b10746424c03684af010e2efa036c4990976130c35c807b03f24f8c3f887a50b3616c484983690746094c3fa873b0fde1d943879341020e0024176801f0ef60c3c1d982b3056a02cc56282eb00d902ce2d8821503de02cc55c94c714c102ce205862d011e10940b088d50ff2117201bc6b900f607e401f93410b620024160807d005e4f8c3f887f50f4a1cec03a825305da00dc849407583f216c41d289fd140e135c30a862d011e10943e0813700ea2742017c4ab094a00ba051c9e313e2435c84d91fe811b12ac55c407b8c4a01ec0468009014602cc05c89bb29b21fb485887ef0f1e273c9a09577299209b431d89fb0c3e4fc49e38bdb13c204dc2178a050126201a05cd1b9139d02ce00d808d81464d0403d808c816306347d140a385ea028c03d801b139d026e29085290135028e17a82df00f60234051933f0fde1e3c31282b70c1e55dc5c9852104a242440dd80408147189499f87ef0e421e3c15b860f2aee523c29090912542064ca3c8178811b0e9499f87ef0f1e1894299957680f7089403d808d29da0102046c0a300f6023431290bd056e0bb430787f10fde1fb43fa879d0e421e3c824873b22ca55dc15c93e705760c341858521045614bc44880d721221b3c0c986eb050a0a2c13593f4814701ec046801b0c4a05e495085212aee1f2c815876f284e08ba03dc08d298e1894a768867056e0bb4307808710b629a453984a5284e4bb40ca8a3500f61fbc29d853901ae1c84145881701ee551204dcbc90081023612982b701030bb45c940758c3e09b40cf4065874a2afc032825316f101965bc8065238a2c0410783a527ce0e8c3958b7f0f4a224c00383fb0bb22cc2032cb7b056e4be41d24059801a019435c84af093201640408b5d171601d43148a0b2aee0bb405840818d7202045ac81f90c5a281c2cb835e810318943b787ef0f1e55da02cc0650976130c257849900b201b60eb89370d7201d415b8b59127e24ec0fc862d0b62425c503806d0fea08ec2cb873b158a003c18782f506d203648928f6280eb1ae415b8b8a80b31484032861f0d7212ec25f84c3095e02045c38b8b0a5214cc03a8b8116fe1a24aad805909f9020635c80810c4a53da040c6b9093201b403dd11d0d3101d6036861f0ce64d047b18f551ec23afc7b283670c024ccc0c0817f0926)) (q (ReplayFast.packedGroup 6 0x2e4401f81f8828b0e0c1c380a3204602ca09ac0d7066a0cfc78580b0826316f406b84a70c5a1a543f8907d026104ce2de80d7094e18b434a87f120fa493c0688131a9b60172097c0d10d3a035a066c1c7019a088c8dd412d8c3611ac03b84408257493c05d412989520372077d3e30ede07e2044cad926fe06d2016c53120a2380401640618242033a016cb6f09522d2a009c0030026418403087ed0d8a00b2030d1ff285227a2016c00305de45b41d291b10c26485433f40138006004c511802d0c6a00b40018013140241844fa8a2703be18ec50e402d8006004c83089f5005a279c50084a906762704201838305de0184513903703be1f8c49a8a1c80c3280483089f50c3611ac8f48125064214842bc8b25074a4f2450e402d8006004c500906113ea10bc17791b12046488c1d281370c2245b43f187e122821e743c78a232662287401680610f9e4b6c133848c80c3288c51386291e624c7c190845f087d00b62f986230c66548451340038056000c06282ef13ee50a43f686c50059000e015806105de0224500842514464a8c3f087db0eca1e3c17f89d501de289c02986292aee0fb40018bc481df00ac95187e30f4a164c30d846b17ae01dc4e093112ada4faa03bd24f05f2051c2dc81b902e5018625282ef00c201dc3d789e080ef129423c82fd13f501862528077074a188419885a700c24bac146806a80ef0bbc308916d0ba21f6c13c89fa80c30e84252802b05de1884198904f2252169c86991a725d60f0ca2481e1071e12dc94593ff107e1bd4a1287f10fde1fb43fa87550eca1b1439d86132b2227ec4f789bb0c5a109422c80ef00c2482c2aa824d16cd00b62d58a04803f04dc01f401391be18e400984b1001201dc8bc802d23e646d41aa801f136226cc1d889b8803f007c4f78a17051227ea01bc009006d049e0bf810d02e9027e08c82df00a100ee2da803a810f2da4915407780120d42015c00900aa009e31c800922f242ec17d826d27d24964013815104ba2b641278076804f027c8da82dc800f2a640038a9f004e2a3c25683d3010d009e0438613000e2a7c83082ef00562a4a003c087153200240038a9b291a1f24020400780122a6400388930c62186c56a914703d61f240208251001a4c9c952802709a9049633280590cbd031650581250fb6417406293e71591031605c82ef024a1f8c3d2870f0b42184c0628a6f28162b745bf8193170e049c10c86190a422f5c281843925c60ac486340c5941604943f187a511de2e0405c85a1249e0be413680c5031a2e1c1299451171618d422340c591de2e040628a0b16fe505c5c340c58916493c0a181470189049e05c82ef170e282c1298b8b00a6082410188ef1701049682680b882473ad4742816d1b95029608483b6813f080404f40438086234a005c00b0149015e00580568243002c8b9411f80162f3208ec00b0c4d046e00583be8233002c4be4117801611c2073c00b01cd045600588f28223002c9774109801645fa082c00b057d014e00580528207002c4d441018016251a07fc00b131103f60058ba081f7002c4d240f98016233a07bc00b124503d60058aac81e7002c51240f180162c7a076c00b15c503ae0058aba81cb002c56340e180162ed206fc00b151903760058b7481b7002c57340d980162eb206bc00b16d903560058b9881a7002c5a440d180162a12067c00b16a1032e0058b22818f002c5d940c3801628a2060c00b107502f600588368177002c56f40b980162e32059c00b170902c60058ba4815b002c4c640ab80160bda054c00b15dd028e0058b1a812f002c525408d80162c1a043c00b1539021600588ca80ff002c4f2407d801626fa03dc00b141101d600589fe80df002c4f940678016274a032c00b143501760058a2080b3194432d82ac80ab002c02a404d8f4a23e427540378f9200da024d0550d310116024804508b900fe50f827104de053201dc1ef0e1e1c8c5274035916a4af2015c4a50ba1006e0378a1e801700fc01d800b2a76006ca85804d001a07e430787c9006e016491d80350c5200ac1248a73281a0102015c9cf005626ea02cc01b0aea443a026c03b00364b0201fc61f003600eca9d800b00fa1a34220843f017602f4219807f010602141ab837906ea044c0d1826509aa2d140068aa1033a0554026825a80770194033800b00ba11d402c801b0ce601f4865861f232e1354266843f046602f495d80bb02aa00fc153808506ae0de425b81a3139a067405683cb007601d41d581f91f52400431f900a80cb019c0058059003601f4865861f232e135426682f50882060c0aa936f086210fc05d80bd260202141ab81a3139a0674056806500eb2a845a2819104b5019603281f880cf187c00d918d00b201f404b844080cb288c5cd940d15c1017600d90cd00b20b04005806500ba01d41128066801701648e28617003601f4005407594162b243668b8680bb017456240698e5e494a033c1f916f61b34503405d957e2b0c3c889c880b3006c8ca403784ba25b4006401f84ba062200dc009006e016400f805d00362b8202ec01f00b200dc004807d0c3e01744ea82b70c1e0bb43c8825315a616941608ac92576110421f8423157a0cc4314849f153e063c29085292ab602c40bc405d8ce2016401b800900ba183c13482c11416050492987290e5a) (ReplayFast.packedGroup 6 0x6e25593e30fda42c43f887a50c5a109499b801b0ac64c444a194ba80e3016c25593e30fe61be43f690b10fe21e9483e85b10c5a03e404282df013e46e4046809700be10941288127266e006c2b88563044e08a498894bb039602dc4a1406b81e20adc03f80730101017e04b807f05da021c0b18bb080a3051c10393fa80770bbc17680c280531c3c527824b00760eac12e8c7e804b0b9cabb80070e221f3200bc5fb0591004600180a10022005c830805f004a53cc014805300d6052c028932b02460184006801280d700c4008c011143d005e00b906100be009405f80e3009b134c267846b00a5005e00b81d10296013200bc05f0052044c9698083002d018e00f91e080af12a438940098012015a030c061024204a202ed3eb1499013605581190b11003602a82530406003480c82f9249e054402690f903ce50b456c808926de0a0a026d01923aa0a9411a8ad8806f42ac852403180a60152017c25305de45b43f18611009a15ac994402d80761f8a011c2412676008c13a80708047169c057933b05ae050c0384021800604241298012803712843bf4017886a0272008c02102910016349802e800700ac0358003002200c400b87e30fc245043c78b6f05fa001422f846b206a07e2002c03100062c7400d805d21aa0014190843e8007004425280310006426434c85e9006d000e0018011006201aca01800700ba2b348b687db205650a455b400380461fb436280310022129484c82ef00c600c4177916d005a024c2df8011094a11d4001402d80620bbc00884a508ea23bc03b85b7000700b40014093948e01745394077962a01745c740638bc20252011c26d00221294018922b2202509ca1480ef0c46186c5eb802314be2d942c38076806f123c92086c92305005e008803122da005c00d402d80621684309932c80372c7402e8b9a802300445ab803105de006c3ed916d16f201740518b02803740ac018803728522e1a008c03100220bbc01680312046016c2cf906127264e7c0508b2909320e741cd8b6f003616f47ff81f8805b00c4217813701422dbc016872702962ada008c0a10126018c570803100222e6ca1c803105de45b43ed905d245a494c5438137007e52241f581f925ee2e9a008c995132200c4177866b00ba2c742cf861304d248b496f871123b62a1c3f087db0e6a1f3409b8139027a1c8482e803f29120fac16281f90bfe07ec15b82bb084e0044143406380620bbc25594290fda1b148b680a700c6408c02e81370e4e2b32053c03105de028e2cf845480c700c454c87a100c5024e1368a1f006207e416180930146076c03140a384da287c029814b249e0fb2050c639001212c45c14095806219fc493805d242901ae177803080c7004c018405da09e44a40f283310db610fc235846d0a0a01ac4aa4043a49e0292018c043016600c404a80d70956121406340438062127c06b4031814202ec04a8043026e035c02e80b300c6031c92987290e5a1b24018889303f100c613486710c1e00c2031c05d0166028405d8043026e035c4c2806280bb035c05180c70c5a028405d8043026e230c02e40a3890a0252050c0430142052c05940a1804e031c06b862d093e109404a8043026e509ca8a87f10fde1fb4384907d0eca42c499b85710ac615a41c280a30832017405080ad01a204245d880b502ce117419a81e9014e0bb410b40ad812a035c24f8043026e009c063862d284e1fb48589337070a028c02e8419070254543c591b91202054c2d383c3057a0352050c09501ae127c0218137004e031c31694270fda42c499b8385014610643f986f92a2a1ccc136839f02ee042c05a80ad11de46e40a980a0815b017406b862d01a2029408486c700a60c440d286351ea50256021813701ae034c05680c7094e025442480b2812b02540a58042815b009c04ac0bb01a600ac06b8043026e031c85087ed2092018a021c0430056031a021c0d7095604c4a44804280c747ec02e4043816604c406b862d026a0254021833506f6069434c80ad1675010e09a80d70262018c3f690b1266e0e1405681a500860dea056c57101ae04d44c2813b021204ba031d24901ad010e09980d7084a18b422b845d021a043c0858135130a04c41e580ff015a028c20c80b1081a1d6c0218063266e1b243f9869880c703fc056857105b2069c0c580d10fae04aa021c3670c5a010c20a813f00c61bec2b4918a816304c475883ef128a130c7594095816604d409980d7084a04c41e5862d01fe02b4058811f22021fc43f687f30f3a42c437c9337024e0e140518419019a117422b87c50a1e042c22f852103960dac09f8eab1d621f7c1f785a7128a046c2618094827f010c20a8176819b02cc09a80d7016244043f690b1266e0e141c5842b130a18b409d80d1019a1b1c02e413ba49e02ec194805c819b035c19c91010fe61be407f80d1035206ac0669045016e06040bb40cd8262028c20c80d7024e0f2c07f80ad02f60334021825d1d3504d609980d7084a04c431680ff015a050409f813b0176493c068805d021216fc34c86c70fe21fd40d2907d0e762ec40b680b708ba439419a835d06f602c40d4833d03561af410686c08267035c31687650fde1a62098c0d3026604c40688135017616f406b84a70c5a1a543f6904921621fc43aa8145059e0f84059925302c6))) (q (q (ReplayFast.packedGroup 5 0x3ac07a80370ef600f429082b10082009402a84bb293e4b8c31a92a10c8e045a012c09b01d90056012801500610096177800d0012182403440158016002400685b100aa0164008849909762c5c01b400d8012015408c805308d6186c006800b002a006630980050ba100360069403002601ea00ac2530b620394252804a801b16c412985970f4e07fc11c854f07460b8c0f887330f6200cca0192ff061e0c2c8498101012205fc0c080348017004c033400980560034088800900324a8c3f187a5004a2abc00595710025002e003800b15a6001c0128aaf25461f8c3d2870f2282004c129801507fe01b2012d2a30fc61c3c8a09061018a009400391a90832004c569825300d9009617e8abc8033002495182690fb6417497a8012802f00fc0294009801a002406d8031111603f436680c2801b09b4013800d05de004c000805304a619e4235812d143e032412e80c5002e001c44585ab0fc61f9c3d2873b06160ac49718521271a00bc53c40178b2619ac24782fd0d0631fc0168a64801b009c13680c30076094c006805308d6186c50f812d0c6a041406280df0b6a005c33282b106161c2c39c80fd0f4a44a48498029000d005e0f785b50b2e14848ab90a901fa1ec44458545000e03641c293ca801b030c01d8001801a0002005c88b00610026004800b0b6a037c2d780d9003e005a005c009003e037406d867101f6040c00385950032037c0fb8025007202e483080cf00160e0c19687510eb2412481c86cb09b613742f6920d045a444c93d813d02721b0a012c1f70ce2165402b80cf20c202e41c285bb059d006600480dd01b6001c00b80d9003218bc83080cf0706100c18383db164a03f407085210c3218d42358124803f1264008811c802f002406e80db000e005c830801981720e14167877d21c64bea00bcf0b066a4a8429080cf002e01e2003c007003e00ac065400780060094029861b08d6001c01280530056007c526805d2ada097a003c019025a001a012c02b05de007c000800d13cd006600c802b003e00948308b08804b016c17781a10fb64a8c00140198056007c57880191612013c00140198006164c00c861300c5006602d802b003e2c8415b82c305de1c4439a830d030205fc18587cd04d2182c46b8629004a0064322836b03aa10a400186d502b1007e00f800280d3174402fc4990021012e01b956d0ef5007e00f808b07a5007e02d84ab0c5a017c00380030b6201ac0258069003e0232035c06b0005017e001807300d6017c096809680bf016c25593e30fea1cec038830f030216c43bd82b505661fc483e80f9010a087402f801b011a4184054830300fd) (ReplayFast.packedGroup 4 0x4834189856503ea1972007c1810b6201eca1287ef0eca18f405e80c10d2601d400784b7084a0f2c0098409011e449446a4013884a06042d894250fde1d94a1f801b06ce2352006c001000a002c00482df23720294010825d00a2014c04f807b094a004c03d82df00ea18b4007800d002a0d7a007c0750c5a01ec252800f002b041c4458114801b148431685b1284a1fbc3b287f50e761294212820d0fe21d5483e8635237201f413680bd0b9e07d4037800d01ce17141748511028648ca006d1b900fa16c4a1287f10eaa41f405e862d0fde1d943fa873b094a109410681f500de0da41ff85210c6a09b406086790c8e4b8c158831103020034003943f004614b414881d900c900360478137008d00060008009000a003417685b10d26007c01b852104a61dec158801c801b11ac000c053001a0002009c4bb0cb60262006c2df0016001402991b901490016002800905de418400c400580121a4c00684b70026094c2c98009001a001417785d10bc2003c1ff804902fa0132006c00900be0f4a005c0090b62002c00687a700250036004800d00164184090801500ea18b42d880550f0a04dc00b40158b6242943fa873b0fda41243f787650fe21e9438792f501d217bc2f5804501ed002e08c80150016094c0068677001216c483080110242)) (q (ReplayFast.packedGroup 2 0x4402c802100fa018403784bb214a0cec3f8800720fa1e9482c920d25c61594372400d88d6002c006812d0041003600485b1000a000403d94250fea1cec252800d00161dec18782b3056a04b40be80090b620014000807b284a1fc43d2875520fa02f403e801300de003c26783ff083204542ed4013870e) (ReplayFast.packedGroup 1 0x18001000a002c004800700a603cc05282b70c1e23bc446852900c9001e0008005001600242d88693001a052c021924f20c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27789 : (runProg 6 (evenMask 217) (s27789,get4 s27789 0) p27789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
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
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h31 h32 h64 h74 h78 h86 h91 h96 h106 h107 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27789 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4122 u86 86),(R Z7836 u64 64),(R u1 Z4 1)⟩,⟨(R u117 Z1064 117),(R (R Z5164 u86 86) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2031,(R Z6146 u74 74),Z2031,Z2031⟩,⟨(R u121 Z2942 121),(R (R Z7138 u31 31) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z171 68),Z4389,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u26 Z1305 26),Z5306,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2321,Z6486,Z2321,Z2321⟩,⟨(R Z3181 u64 64),(R (R Z7289 u64 64) u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4550,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5681,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2609,Z6827,Z2609,Z2609⟩,⟨Z3500,Z7474,Z3500,Z3500⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4708,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1871,Z5831,Z1871,Z1871⟩,⟨(R u117 Z2743 117),(R Z6970 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3745,Z7675,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4168 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1132,(R (R Z5188 u86 86) u120 120),Z1132,Z1132⟩,⟨(R Z2079 u120 120),Z6246,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7185,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4414,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1386 91),(R Z5533 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2415,Z6546,Z2415,Z2415⟩,⟨Z3244,(R Z7344 u31 31),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z560 4),(R Z4614 u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1712,Z5706,Z1712,Z1712⟩,⟨Z2666,(R Z6882 u64 64),Z2666,Z2666⟩,⟨Z3566,Z7506,Z3566,Z3566⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4726,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1924,Z5862,Z1924,Z1924⟩,⟨(R u53 Z2762 53),(R Z7006 u31 31),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3795,(R (R Z7704 u31 31) u64 64),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z88,(R Z4186 u86 86),Z88,Z88⟩,⟨Z1178,(R Z5249 u107 107),Z1178,Z1178⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z6330,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R Z3073 u64 64),(R Z7226 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z330,(R Z4500 u120 120),Z330,Z330⟩,⟨(R (R Z1446 u90 90) u96 96),Z5561,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u112 Z2489 112),Z6654,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3323,(R Z7425 u31 31),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z615 15),Z4640,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1787,(R Z5743 u120 120),Z1787,Z1787⟩,⟨Z2690,Z6909,Z2690,Z2690⟩,⟨Z3635,Z7567,Z3635,Z3635⟩⟩,⟨⟨Z966,(R Z5072 u86 86),Z966,Z966⟩,⟨(R Z1971 u110 110),Z5978,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2822 53),Z7028,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3835,Z7760,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4236,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5282 u107 107),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2252,Z6402,Z2252,Z2252⟩,⟨Z3100,Z7254,Z3100,Z3100⟩⟩,⟨⟨(R u68 Z366 68),Z4524,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5583 u120 120),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6785,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3376,Z7450,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z706 15),Z4685,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1831 4),(R (R Z5803 u107 107) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2723 53),Z6935,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3692,Z7646,Z3692,Z3692⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5134 u86 86) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2003,Z6078,Z2003,Z2003⟩,⟨(R u57 Z2914 57),(R Z7071 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3876,(R Z7807 u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4145 u86 86),(R Z7841 u64 64),(R u1 Z9 1)⟩,⟨Z1087,(R Z5170 u86 86),Z1087,Z1087⟩,⟨Z2042,(R (R Z6166 u64 64) u74 74),Z2042,Z2042⟩,⟨Z2946,(R Z7155 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z175,Z4400,Z175,Z175⟩,⟨(R u26 Z1313 26),Z5310,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2345 u110 110),(R Z6492 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3199,Z7295,Z3199,Z3199⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4592 u107 107),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1623 32),Z5686,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2623,(R Z6838 u64 64),Z2623,Z2623⟩,⟨Z3527,(R Z7478 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z814 1),(R Z4713 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1888 53),Z5835,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2748 117),Z6976,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3763,(R (R Z7684 u64 64) u110 110),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4174 u86 86) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1153 u31 31),(R Z5192 u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u57 Z2099 57),Z6266,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3002 57),Z7192,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z249 u14 14),Z4470,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u91 Z1390 91),(R Z5538 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u15 Z2419 15),Z6557,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3258,(R Z7376 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u4 Z566 4),(R Z4618 u107 107),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u106 Z1743 106),(R (R Z5721 u107 107) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2671,(R Z6889 u74 74),Z2671,Z2671⟩,⟨Z3593,(R Z7511 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z924,Z4731,Z924,Z924⟩,⟨Z1937,Z5866,Z1937,Z1937⟩,⟨(R u117 Z2787 117),Z7013,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3803,(R Z7722 u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4206,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1184 32),Z5255,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2193,(R Z6346 u64 64),Z2193,Z2193⟩,⟨Z3083,Z7235,Z3083,Z3083⟩⟩,⟨⟨(R u4 Z335 4),Z4504,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1471 u31 31),Z5565,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u112 Z2499 112),(R Z6670 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3337,Z7432,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z634 78),Z4644,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1797,(R Z5748 u120 120),Z1797,Z1797⟩,⟨Z2700,Z6914,Z2700,Z2700⟩,⟨Z3651,(R Z7587 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z978 4),(R Z5107 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1976 u110 110),(R Z5994 u31 31),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2846 117),Z7034,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3854,(R Z7768 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4240 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5288 u120 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6425,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3104,(R Z7263 u31 31),Z3104,Z3104⟩⟩,⟨⟨(R u68 Z373 68),Z4533,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u26 Z1507 26),(R Z5654 u107 107),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2576,Z6791,Z2576,Z2576⟩,⟨Z3412,(R (R Z7457 u31 31) u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z712 15),Z4690,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1837 4),(R Z5809 u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z6939,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3722,(R Z7651 u64 64),Z3722,Z3722⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5139 u86 86) u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2012,(R Z6102 u74 74),Z2012,Z2012⟩,⟨(R u57 Z2921 57),(R Z7079 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3880,Z7820,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4154 u86 86) u107 107),(R Z7848 u64 64),(R u1 Z18 1)⟩,⟨Z1097,(R Z5180 u86 86),Z1097,Z1097⟩,⟨Z2053,Z6186,Z2053,Z2053⟩,⟨(R u57 Z2951 57),(R (R Z7171 u64 64) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4405 u120 120),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u91 Z1372 91),(R Z5523 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6510,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R Z3209 u110 110),Z7301,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4602 u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5696,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2645,(R Z6848 u31 31),Z2645,Z2645⟩,⟨Z3533,(R Z7484 u110 110),Z3533,Z3533⟩⟩,⟨⟨Z859,(R Z4717 u120 120),Z859,Z859⟩,⟨(R u117 Z1905 117),Z5854,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),(R Z6983 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3780,Z7694,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R Z4178 u86 86),Z35,Z35⟩,⟨Z1158,Z5227,Z1158,Z1158⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6298,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3026 121),Z7196,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4480 u107 107),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1394,(R Z5551 u107 107),Z1394,Z1394⟩,⟨(R u112 Z2430 112),(R Z6568 u64 64),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3263,Z7385,Z3263,Z3263⟩⟩,⟨⟨(R u68 Z589 68),Z4630,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u106 Z1755 106),Z5726,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2675,(R (R Z6900 u64 64) u74 74),Z2675,Z2675⟩,⟨Z3613,Z7528,Z3613,Z3613⟩⟩,⟨⟨(R Z941 u27 27),(R Z5062 u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1947,(R Z5870 u120 120),Z1947,Z1947⟩,⟨(R u53 Z2808 53),Z7019,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3826,(R (R Z7740 u31 31) u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4218 u107 107),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1191 32),(R Z5264 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2204,Z6361,Z2204,Z2204⟩,⟨Z3091,(R Z7239 u31 31),Z3091,Z3091⟩⟩,⟨⟨(R u4 Z345 4),Z4508,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1479,Z5575,Z1479,Z1479⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z6733 u74 74),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3352,Z7436,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z681 78),Z4673,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1815 u107 107),Z5752,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2713 u120 120),Z6920,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3682,(R Z7626 u64 64),Z3682,Z3682⟩⟩,⟨⟨(R u4 Z986 4),(R Z5112 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1981,Z6038,Z1981,Z1981⟩,⟨Z2875,(R Z7038 u74 74),Z2875,Z2875⟩,⟨Z3861,(R Z7789 u31 31),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4247,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5298,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u112 Z2285 112),Z6450,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7274 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z387,(R Z4540 u120 120),Z387,Z387⟩,⟨(R u32 Z1515 32),Z5662,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2585,Z6803,Z2585,Z2585⟩,⟨Z3420,Z7462,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z720 15),(R Z4696 u120 120),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1853 68),(R Z5814 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z6944,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3732,(R (R Z7659 u31 31) u64 64),Z3732,Z3732⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5145 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2023,(R Z6118 u74 74),Z2023,Z2023⟩,⟨(R u57 Z2929 57),(R (R Z7109 u31 31) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3884,Z7825,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4160 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R Z5184 u86 86),Z1101,Z1101⟩,⟨(R u112 Z2058 112),Z6210,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2974 121),(R Z7179 u31 31),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4410,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1377 91),(R Z5528 u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2401,Z6537,Z2401,Z2401⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7334 u31 31),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4609 u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1692 65),(R Z5702 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z6872,Z2661,Z2661⟩,⟨Z3540,(R Z7488 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z894,Z4721,Z894,Z894⟩,⟨(R u117 Z1913 117),(R Z5858 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),Z6998,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3786,(R Z7699 u31 31),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4182 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1165,Z5232,Z1165,Z1165⟩,⟨(R u106 Z2164 106),Z6310,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7201 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u15 Z301 15),Z4493,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1412 32),(R Z5556 u107 107),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2485 112),Z6634,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u112 Z3302 112),Z7400,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4636 u120 120),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1773,Z5738,Z1773,Z1773⟩,⟨Z2680,Z6905,Z2680,Z2680⟩,⟨Z3617,Z7543,Z3617,Z3617⟩⟩,⟨⟨(R u91 Z954 91),(R Z5068 u86 86),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1962,(R Z5958 u74 74),Z1962,Z1962⟩,⟨(R u53 Z2818 53),(R Z7023 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3830,Z7751,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4229,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1205,(R Z5277 u107 107),Z1205,Z1205⟩,⟨Z2212,Z6378,Z2212,Z2212⟩,⟨Z3096,(R Z7247 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u4 Z352 4),Z4512,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1497,Z5579,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6745 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3359,Z7442,Z3359,Z3359⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z4680 u120 120),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R u4 Z1822 4),(R Z5793 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2717 u120 120),Z6926,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3688,Z7635,Z3688,Z3688⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5129 u86 86) u107 107),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1995,Z6061,Z1995,Z1995⟩,⟨Z2882,(R Z7056 u74 74),Z2882,Z2882⟩,⟨Z3868,Z7800,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4376,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u26 Z1290 26),Z5302,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2316,Z6469,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7279 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4545,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1590 91),(R (R Z5676 u107 107) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2601,Z6821,Z2601,Z2601⟩,⟨Z3465,(R Z7470 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4702,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u68 Z1860 68),(R Z5824 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),(R Z6958 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3738,Z7667,Z3738,Z3738⟩⟩,⟨⟨(R u53 Z1039 53),(R (R Z5159 u86 86) u107 107),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2027,(R Z6130 u74 74),Z2027,Z2027⟩,⟨(R u121 Z2934 121),(R (R Z7117 u64 64) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z3938 u107 107),Z7830,(R Z3938 u107 107),(R Z3938 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4124 u86 86),(R Z7837 u110 110),(R u1 Z6 1)⟩,⟨(R u117 Z1065 117),(R Z5166 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,(R (R Z6154 u74 74) u110 110),Z2033,Z2033⟩,⟨(R u121 Z2943 121),(R (R Z7139 u31 31) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z172 68),Z4390,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u26 Z1308 26),(R Z5307 u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2334,(R Z6489 u64 64),Z2334,Z2334⟩,⟨(R Z3182 u64 64),Z7290,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4552,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1617 32),(R Z5683 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2610,(R Z6828 u64 64),Z2610,Z2610⟩,⟨Z3501,(R Z7475 u110 110),Z3501,Z3501⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4709 u120 120),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u53 Z1874 53),(R Z5832 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),Z6971,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3746,(R Z7677 u64 64),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4169 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,(R (R Z5189 u86 86) u120 120),Z1135,Z1135⟩,⟨Z2083,Z6250,Z2083,Z2083⟩,⟨Z2999,(R Z7187 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z218 65),Z4416,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1387 91),Z5534,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u15 Z2416 15),Z6549,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3245,(R Z7361 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z561 4),(R Z4615 u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1734 u42 42),Z5707,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2667,(R Z6883 u64 64),Z2667,Z2667⟩,⟨Z3568,(R Z7508 u110 110),Z3568,Z3568⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4728,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1928,(R Z5863 u120 120),Z1928,Z1928⟩,⟨(R u53 Z2763 53),(R (R Z7008 u31 31) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3799,Z7713,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4188 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1179,Z5250,Z1179,Z1179⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z6334 u110 110),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R Z3074 u64 64),Z7227,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z332 u79 79),Z4501,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1447,(R Z5562 u120 120),Z1447,Z1447⟩,⟨(R u112 Z2490 112),Z6661,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3325,Z7428,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z631 78),Z4641,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1788,Z5745,Z1788,Z1788⟩,⟨Z2691,Z6910,Z2691,Z2691⟩,⟨Z3637,Z7576,Z3637,Z3637⟩⟩,⟨⟨Z970,(R Z5103 u86 86),Z970,Z970⟩,⟨(R Z1972 u110 110),Z5982,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2843 117),(R Z7030 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3837,(R Z7762 u64 64),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4237 u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5283 u107 107),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6406,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3101,(R Z7256 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u68 Z367 68),Z4529,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1502 32),Z5584,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6787,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3380,(R Z7452 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z707 15),Z4686,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1833 4),(R Z5806 u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z6936,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3696,Z7647,Z3696,Z3696⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5135 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2008,Z6089,Z2008,Z2008⟩,⟨(R u57 Z2917 57),(R Z7072 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3877,(R (R Z7814 u64 64) u110 110),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4146 u86 86),(R Z7842 u64 64),(R u1 Z11 1)⟩,⟨Z1088,(R Z5171 u86 86),Z1088,Z1088⟩,⟨Z2046,Z6170,Z2046,Z2046⟩,⟨(R u57 Z2947 57),(R Z7160 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4401,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u26 Z1314 26),Z5311,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2346 u110 110),Z6493,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3205 u110 110),(R Z7298 u31 31),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z493,(R Z4597 u107 107),Z493,Z493⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5693,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2634,(R Z6839 u31 31),Z2634,Z2634⟩,⟨Z3528,Z7481,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z825 1),(R Z4714 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u53 Z1891 53),Z5836,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2751 117),Z6979,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3775,(R Z7686 u64 64),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4175 u86 86) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1154 u31 31),Z5223,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u57 Z2100 57),Z6270,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3010 57),(R Z7193 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4477 u107 107),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u91 Z1391 91),Z5539,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u15 Z2420 15),Z6558,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3259,Z7377,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z577 68),(R Z4620 u107 107),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1744,(R Z5722 u107 107),Z1744,Z1744⟩,⟨Z2672,(R (R Z6892 u31 31) u74 74),Z2672,Z2672⟩,⟨Z3594,(R Z7518 u110 110),Z3594,Z3594⟩⟩,⟨⟨Z930,Z4732,Z930,Z930⟩,⟨Z1939,Z5867,Z1939,Z1939⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7015 u64 64),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3806,Z7724,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4209,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1186,Z5256,Z1186,Z1186⟩,⟨Z2194,Z6350,Z2194,Z2194⟩,⟨Z3085,Z7236,Z3085,Z3085⟩⟩,⟨⟨(R u4 Z339 4),Z4505,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1472,Z5572,Z1472,Z1472⟩,⟨(R u112 Z2500 112),(R Z6710 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3339,(R Z7433 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z635 78),Z4645,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1803,(R Z5749 u120 120),Z1803,Z1803⟩,⟨Z2701,Z6915,Z2701,Z2701⟩,⟨Z3671,(R Z7596 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R u4 Z980 4),(R Z5109 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1977,Z6006,Z1977,Z1977⟩,⟨(R u117 Z2847 117),(R Z7035 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3858,(R Z7779 u31 31),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4242,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5289,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6426,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7264 u31 31) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4534,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1509,(R Z5659 u120 120),Z1509,Z1509⟩,⟨Z2581,Z6798,Z2581,Z2581⟩,⟨Z3413,(R Z7458 u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z714 15),Z4692,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1838 4),(R (R Z5811 u107 107) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z6940,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3725,(R Z7654 u31 31),Z3725,Z3725⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5142 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2014,(R Z6106 u74 74),Z2014,Z2014⟩,⟨(R u57 Z2922 57),(R Z7080 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3881,Z7821,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4156 u86 86) u107 107),(R (R Z7850 u64 64) u110 110),(R u65 Z20 65)⟩,⟨Z1098,(R Z5181 u86 86),Z1098,Z1098⟩,⟨(R Z2054 u48 48),Z6193,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 (R u26 Z2953 26) 57),(R (R Z7172 u64 64) u74 74),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4406 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1373 91),Z5524,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6526,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3211,(R Z7303 u110 110),Z3211,Z3211⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4604 u107 107),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1659,Z5697,Z1659,Z1659⟩,⟨Z2649,(R Z6850 u31 31),Z2649,Z2649⟩,⟨Z3534,(R (R Z7485 u64 64) u110 110),Z3534,Z3534⟩⟩,⟨⟨Z864,(R Z4718 u120 120),Z864,Z864⟩,⟨(R u117 Z1907 117),Z5855,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z6989,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3782,(R Z7696 u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4179 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1160,Z5229,Z1160,Z1160⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6302,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3027 121),(R Z7198 u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z277 u86 86),Z4482,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5553 u107 107),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u112 Z2435 112),(R Z6577 u31 31),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3291,(R Z7387 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u68 Z590 68),Z4632,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1761,(R Z5728 u120 120),Z1761,Z1761⟩,⟨Z2677,Z6901,Z2677,Z2677⟩,⟨Z3614,(R Z7530 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z5064 u86 86) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1949,(R Z5871 u120 120),Z1949,Z1949⟩,⟨(R u53 Z2809 53),Z7020,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3827,(R Z7744 u110 110),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4220 u107 107),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u32 Z1197 32),Z5265,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2207,Z6362,Z2207,Z2207⟩,⟨Z3093,Z7243,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z346 4),Z4509,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1481,Z5576,Z1481,Z1481⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6734 u74 74),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3353,Z7438,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z686 78),Z4676,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1816 u107 107),(R Z5790 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2714 u120 120),(R Z6923 u31 31),(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3683,(R Z7631 u64 64),Z3683,Z3683⟩⟩,⟨⟨(R u4 Z987 4),(R Z5113 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1982,Z6042,Z1982,Z1982⟩,⟨Z2878,(R Z7042 u74 74),Z2878,Z2878⟩,⟨Z3862,(R Z7794 u31 31),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4248,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1279 121),(R Z5299 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2287 112),Z6453,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7275,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4541,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u26 Z1518 26),(R Z5672 u107 107),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2598,(R Z6805 u64 64),Z2598,Z2598⟩,⟨Z3422,(R Z7464 u110 110),Z3422,Z3422⟩⟩,⟨⟨(R u15 Z723 15),Z4697,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1854 68),(R Z5815 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),(R Z6945 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3733,Z7661,Z3733,Z3733⟩⟩,⟨⟨(R u53 Z1033 53),(R Z5146 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2024,(R Z6122 u74 74),Z2024,Z2024⟩,⟨(R u121 Z2930 121),(R Z7110 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3885,(R Z7826 u64 64),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4165 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R Z5185 u86 86),Z1102,Z1102⟩,⟨(R u112 Z2065 112),Z6226,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7180,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4411,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1379 91),Z5529,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2412,Z6541,Z2412,Z2412⟩,⟨(R (R Z3235 u31 31) u64 64),Z7337,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4610 u107 107),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1694 65),(R Z5703 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,(R Z6873 u64 64),Z2662,Z2662⟩,⟨Z3543,Z7501,Z3543,Z3543⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4722,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u117 Z1914 117),(R Z5859 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),(R Z7000 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3787,(R Z7700 u31 31),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4183 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1169,Z5233,Z1169,Z1169⟩,⟨(R u106 Z2176 106),(R Z6314 u31 31),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7204,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z304,Z4496,Z304,Z304⟩,⟨(R u32 Z1413 32),(R Z5557 u107 107),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 Z2486 112),Z6642,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7401,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z612 15),Z4637,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1776,Z5740,Z1776,Z1776⟩,⟨Z2681,Z6906,Z2681,Z2681⟩,⟨Z3619,(R Z7551 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z956,(R (R Z5069 u86 86) u120 120),Z956,Z956⟩,⟨Z1963,Z5962,Z1963,Z1963⟩,⟨(R u53 Z2819 53),Z7024,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3831,(R Z7753 u64 64),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4230,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5279 u107 107),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2214,(R Z6386 u110 110),Z2214,Z2214⟩,⟨Z3097,(R Z7248 u31 31),Z3097,Z3097⟩⟩,⟨⟨(R u4 Z353 4),(R Z4518 u107 107),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1498,Z5580,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6749,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3372,(R Z7443 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4681,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u4 Z1825 4),(R Z5794 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2718 u120 120),Z6929,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3689,Z7640,Z3689,Z3689⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5130 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1998,Z6062,Z1998,Z1998⟩,⟨(R Z2883 u64 64),(R (R Z7067 u64 64) u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3873,Z7801,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4380,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u26 Z1299 26),(R Z5303 u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2318,Z6470,Z2318,Z2318⟩,⟨Z3158,Z7280,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z398 1),Z4546,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1592 91),(R Z5677 u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2602,Z6823,Z2602,Z2602⟩,⟨Z3467,Z7471,Z3467,Z3467⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4704,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u68 Z1862 68),Z5825,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),Z6964,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3739,Z7670,Z3739,Z3739⟩⟩,⟨⟨(R u53 Z1041 53),(R (R (R Z5161 u86 86) u107 107) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2028,(R (R Z6134 u31 31) u74 74),Z2028,Z2028⟩,⟨(R u121 Z2936 121),(R Z7120 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3942,(R Z7831 u64 64),Z3942,Z3942⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4136 u86 86),(R (R Z7839 u64 64) u110 110),(R u1 Z7 1)⟩,⟨(R u117 Z1067 117),(R (R Z5168 u86 86) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2034,(R Z6158 u74 74),Z2034,Z2034⟩,⟨(R u121 Z2944 121),(R Z7146 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z173 68),Z4392,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u26 Z1310 26),(R Z5308 u120 120),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2342 u110 110),(R Z6490 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3183,(R Z7291 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z431 65),(R Z4590 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1618 32),Z5684,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2611,(R Z6830 u31 31),Z2611,Z2611⟩,⟨Z3505,Z7476,Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4710 u120 120),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u53 Z1879 53),(R Z5833 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),(R Z6973 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3749,(R Z7681 u64 64),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4172 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1150 u31 31),(R Z5190 u86 86),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u57 Z2095 57),Z6253,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3000 57),Z7190,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4420,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1388 91),Z5536,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u15 Z2417 15),(R Z6553 u110 110),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3246,(R Z7365 u31 31),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z563 4),(R Z4616 u107 107),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1736 u42 42),(R Z5717 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2668,(R Z6885 u74 74),Z2668,Z2668⟩,⟨Z3589,Z7509,Z3589,Z3589⟩⟩,⟨⟨Z917,Z4729,Z917,Z917⟩,⟨Z1931,(R Z5864 u120 120),Z1931,Z1931⟩,⟨(R u117 Z2784 117),Z7009,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3800,Z7715,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4199,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1181,Z5253,Z1181,Z1181⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z6338,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R Z3075 u64 64),Z7228,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z333 u79 79),Z4502,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1469 u31 31),Z5563,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u112 Z2497 112),Z6662,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3331,Z7429,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z632 78),Z4642,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1790,Z5746,Z1790,Z1790⟩,⟨Z2694,Z6911,Z2694,Z2694⟩,⟨Z3641,(R Z7577 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u4 Z973 4),(R Z5104 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1974 u110 110),Z5986,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2844 117),(R Z7031 u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3839,(R (R Z7765 u64 64) u110 110),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4238 u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5284 u107 107),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R Z2266 u42 42),Z6409,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3102,(R Z7259 u31 31),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z371 68),Z4530,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1504 32),Z5585,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6789 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,(R Z7455 u31 31),Z3382,Z3382⟩⟩,⟨⟨(R u15 Z709 15),Z4688,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1834 4),(R (R Z5807 u107 107) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R Z6937 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3719,(R Z7648 u110 110),Z3719,Z3719⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5136 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2009,(R Z6098 u64 64),Z2009,Z2009⟩,⟨(R u57 Z2918 57),(R Z7076 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3878,(R Z7816 u64 64),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4148 u86 86),(R Z7843 u110 110),(R u1 Z12 1)⟩,⟨Z1090,(R Z5178 u86 86),Z1090,Z1090⟩,⟨(R Z2051 u48 48),Z6174,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2948 57),(R (R Z7162 u64 64) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4402,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1368 91),Z5312,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2347,Z6494,Z2347,Z2347⟩,⟨(R Z3207 u110 110),Z7299,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4598 u107 107),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5694 u120 120),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2635,Z6845,Z2635,Z2635⟩,⟨Z3530,(R Z7482 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z840 65),(R Z4715 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1900 117),Z5837,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),Z6980,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3776,(R Z7687 u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4176 u86 86) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1155 u31 31),Z5224,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u57 Z2102 57),Z6286,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3011 57),Z7194,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4478 u107 107),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u91 Z1392 91),Z5540,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u15 Z2421 15),Z6561,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3260,Z7380,Z3260,Z3260⟩⟩,⟨⟨(R u68 Z580 68),Z4626,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u106 Z1746 106),(R Z5723 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2673,(R Z6895 u74 74),Z2673,Z2673⟩,⟨Z3595,Z7520,Z3595,Z3595⟩⟩,⟨⟨(R Z938 u27 27),(R Z5059 u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1942,Z5868,Z1942,Z1942⟩,⟨Z2806,Z7016,Z2806,Z2806⟩,⟨Z3809,(R Z7732 u64 64),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4210,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1187 32),Z5257,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2196,Z6354,Z2196,Z2196⟩,⟨Z3087,(R Z7237 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z340 4),Z4506,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1473 u31 31),(R Z5573 u120 120),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6716,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3341,Z7434,Z3341,Z3341⟩⟩,⟨⟨(R Z651 u79 79),Z4646,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1813 u107 107),Z5750,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2706,(R Z6916 u64 64),Z2706,Z2706⟩,⟨Z3675,Z7615,Z3675,Z3675⟩⟩,⟨⟨(R u4 Z982 4),(R Z5110 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1978,(R Z6030 u74 74),Z1978,Z1978⟩,⟨(R u117 Z2848 117),(R Z7036 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3859,(R Z7784 u31 31),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4245,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5290,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6430,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7271 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4536,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5660,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2582,Z6800,Z2582,Z2582⟩,⟨Z3415,(R Z7459 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z716 15),(R Z4693 u120 120),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1848 68),(R (R Z5812 u107 107) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),(R Z6942 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3726,(R (R Z7656 u31 31) u110 110),Z3726,Z3726⟩⟩,⟨⟨Z1023,(R Z5143 u86 86),Z1023,Z1023⟩,⟨Z2018,(R Z6110 u74 74),Z2018,Z2018⟩,⟨(R u57 Z2927 57),(R Z7087 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3882,(R Z7822 u64 64),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4157 u86 86),(R (R Z7851 u64 64) u110 110),(R u65 Z21 65)⟩,⟨Z1099,(R Z5182 u86 86),Z1099,Z1099⟩,⟨(R Z2055 u48 48),Z6194,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 (R u26 Z2955 26) 57),Z7173,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4408 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1374 91),Z5526,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z6530 u64 64),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R Z3232 u64 64),Z7304,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4606 u107 107) u120 120),Z546,Z546⟩,⟨(R u1 Z1663 1),(R Z5698 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z6862 u64 64),Z2658,Z2658⟩,⟨Z3536,Z7486,Z3536,Z3536⟩⟩,⟨⟨(R u26 Z882 26),(R Z4719 u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u117 Z1909 117),Z5856,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),(R Z6991 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3783,(R Z7697 u31 31),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4180 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1161,Z5230,Z1161,Z1161⟩,⟨(R u121 Z2126 121),Z6306,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7199,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z281,Z4489,Z281,Z281⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z5554 u107 107),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2441,(R Z6578 u31 31),Z2441,Z2441⟩,⟨(R u112 Z3293 112),(R Z7396 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4633 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1765,Z5729,Z1765,Z1765⟩,⟨Z2678,Z6902,Z2678,Z2678⟩,⟨Z3615,Z7540,Z3615,Z3615⟩⟩,⟨⟨(R Z943 u27 27),(R Z5065 u86 86),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1954,Z5872,Z1954,Z1954⟩,⟨(R u53 Z2810 53),(R Z7021 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3828,(R Z7747 u64 64),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4222,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u32 Z1200 32),Z5266,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2209,Z6374,Z2209,Z2209⟩,⟨Z3094,Z7245,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z347 4),Z4510,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1495,(R Z5577 u120 120),Z1495,Z1495⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z6736 u74 74),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3355,(R Z7440 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z692 78),(R Z4677 u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1817 u107 107),(R Z5791 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2715 u120 120),Z6924,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3684,Z7633,Z3684,Z3684⟩⟩,⟨⟨(R u4 Z989 4),(R Z5114 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,Z6046,Z1984,Z1984⟩,⟨(R Z2880 u64 64),(R (R Z7052 u64 64) u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3864,(R (R Z7795 u31 31) u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4250,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1280 121),Z5300,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6455,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7277 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4542,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u78 Z1536 78),(R Z5674 u107 107),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2599,Z6812,Z2599,Z2599⟩,⟨Z3460,Z7466,Z3460,Z3460⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4700,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u68 Z1857 68),(R Z5816 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z6947,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3735,(R Z7663 u110 110),Z3735,Z3735⟩⟩,⟨⟨(R u53 Z1036 53),(R Z5147 u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2025,(R Z6126 u74 74),Z2025,Z2025⟩,⟨(R u121 Z2932 121),(R Z7112 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3886,(R Z7827 u110 110),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4166 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R Z5186 u86 86),Z1129,Z1129⟩,⟨(R u112 Z2067 112),Z6234,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2977 121),Z7181,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4412,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1381 91),Z5530,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2413,Z6542,Z2413,Z2413⟩,⟨(R Z3237 u31 31),Z7341,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4612 u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1698 65),(R Z5704 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,(R Z6877 u64 64),Z2663,Z2663⟩,⟨Z3550,Z7502,Z3550,Z3550⟩⟩,⟨⟨(R Z913 u86 86),Z4724,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1917 117),Z5860,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),(R Z7003 u31 31),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3789,(R (R Z7701 u31 31) u110 110),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4184 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1172,Z5234,Z1172,Z1172⟩,⟨(R (R u106 Z2183 106) u110 110),Z6322,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3052,Z7205,Z3052,Z3052⟩⟩,⟨⟨(R Z328 u79 79),(R Z4497 u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1429 91),(R Z5558 u107 107),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2487 112),Z6646,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3317,Z7411,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z613 15),Z4638,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1779,Z5741,Z1779,Z1779⟩,⟨Z2683,Z6907,Z2683,Z2683⟩,⟨Z3620,(R Z7556 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u91 Z958 91),(R Z5070 u86 86),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1966,Z5966,Z1966,Z1966⟩,⟨(R u53 Z2820 53),Z7025,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3832,Z7756,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4232,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5280 u107 107),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2215,Z6394,Z2215,Z2215⟩,⟨Z3098,Z7250,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z361 68),(R Z4520 u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1499,(R Z5581 u120 120),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6779,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3373,(R Z7444 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z4682,(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R u4 Z1827 4),(R Z5795 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),(R Z6931 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3690,Z7641,Z3690,Z3690⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5132 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2000,Z6074,Z2000,Z2000⟩,⟨(R Z2884 u64 64),(R Z7068 u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3874,Z7805,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4386 u107 107),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u26 Z1300 26),Z5304,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2319,Z6471,Z2319,Z2319⟩,⟨(R Z3179 u64 64),(R Z7282 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4548,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1594,(R Z5678 u107 107),Z1594,Z1594⟩,⟨Z2607,(R Z6825 u110 110),Z2607,Z2607⟩,⟨Z3493,Z7472,Z3493,Z3493⟩⟩,⟨⟨Z758,Z4705,Z758,Z758⟩,⟨(R u68 Z1863 68),Z5826,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),Z6965,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3741,(R Z7672 u64 64),Z3741,Z3741⟩⟩,⟨⟨(R u53 Z1043 53),(R (R Z5162 u86 86) u107 107),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2029,(R Z6142 u74 74),Z2029,Z2029⟩,⟨(R u121 Z2937 121),(R Z7129 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3951,(R Z7832 u64 64),Z3951,Z3951⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4141 u86 86),Z7840,(R u1 Z8 1)⟩,⟨(R u117 Z1069 117),(R Z5169 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2040,(R Z6162 u74 74),Z2040,Z2040⟩,⟨(R u121 Z2945 121),(R (R Z7151 u64 64) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z174 68),Z4397,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u26 Z1311 26),(R Z5309 u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2344 u110 110),(R Z6491 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3197,(R Z7292 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R Z436 u74 74),(R Z4591 u107 107),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u32 Z1620 32),Z5685,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2613,Z6833,Z2613,Z2613⟩,⟨Z3506,Z7477,Z3506,Z3506⟩⟩,⟨⟨Z811,(R Z4712 u120 120),Z811,Z811⟩,⟨(R u53 Z1885 53),(R Z5834 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),Z6975,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3756,(R Z7683 u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4173 u86 86) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1151 u31 31),(R Z5191 u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u57 Z2097 57),Z6254,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3001 57),Z7191,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z228,Z4469,Z228,Z228⟩,⟨(R u91 Z1389 91),Z5537,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,(R Z6554 u110 110),Z2418,Z2418⟩,⟨Z3247,(R (R Z7369 u31 31) u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u4 Z564 4),(R Z4617 u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1738 u42 42),(R Z5720 u107 107),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2670,(R Z6886 u74 74),Z2670,Z2670⟩,⟨Z3591,Z7510,Z3591,Z3591⟩⟩,⟨⟨Z918,Z4730,Z918,Z918⟩,⟨Z1935,(R Z5865 u120 120),Z1935,Z1935⟩,⟨(R u117 Z2785 117),Z7010,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3801,Z7720,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4200,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1182,(R Z5254 u120 120),Z1182,Z1182⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),Z6342,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R Z3078 u64 64),(R Z7229 u31 31),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z334,Z4503,Z334,Z334⟩,⟨(R Z1470 u31 31),Z5564,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u112 Z2498 112),Z6666,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3335,Z7431,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z633 78),Z4643,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1791,(R Z5747 u120 120),Z1791,Z1791⟩,⟨Z2696,(R Z6913 u110 110),Z2696,Z2696⟩,⟨Z3642,Z7586,Z3642,Z3642⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5106 u86 86) u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1975 u110 110),Z5989,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2845 117),(R (R Z7033 u64 64) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3841,(R Z7767 u64 64),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4239 u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1235,Z5286,Z1235,Z1235⟩,⟨(R (R Z2268 u42 42) u48 48),Z6422,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3103,(R Z7262 u31 31),Z3103,Z3103⟩⟩,⟨⟨(R u68 Z372 68),Z4532,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u26 Z1505 26),Z5586,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2560,Z6790,Z2560,Z2560⟩,⟨Z3384,(R Z7456 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u15 Z710 15),Z4689,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1836 4),(R Z5808 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z6938,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3721,Z7649,Z3721,Z3721⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5137 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2010,(R Z6100 u64 64),Z2010,Z2010⟩,⟨(R u57 Z2920 57),(R (R Z7078 u74 74) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3879,(R Z7819 u110 110),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4153 u86 86) u107 107),(R (R Z7845 u64 64) u110 110),(R u1 Z14 1)⟩,⟨Z1093,(R (R Z5179 u86 86) u120 120),Z1093,Z1093⟩,⟨(R Z2052 u48 48),Z6178,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 (R u26 Z2950 26) 57),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4404,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u91 Z1370 91),Z5521,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2356,Z6509,Z2356,Z2356⟩,⟨(R Z3208 u110 110),Z7300,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4600 u107 107),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5695,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2639,(R Z6847 u64 64),Z2639,Z2639⟩,⟨Z3531,(R Z7483 u110 110),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),(R Z4716 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),(R Z5853 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,(R Z6981 u64 64),Z2753,Z2753⟩,⟨Z3778,Z7691,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4177 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1157,(R Z5226 u107 107),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6294,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3013 57),Z7195,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4479 u107 107),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u91 Z1393 91),Z5541,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2429 112),(R Z6565 u64 64),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3261,(R Z7382 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u68 Z581 68),Z4629,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u106 Z1752 106),(R Z5724 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2674,(R Z6898 u74 74),Z2674,Z2674⟩,⟨Z3596,(R Z7521 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z940,(R Z5061 u86 86),Z940,Z940⟩,⟨Z1943,(R Z5869 u120 120),Z1943,Z1943⟩,⟨(R u53 Z2807 53),(R Z7018 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3823,(R Z7735 u31 31),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4212,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1190 32),(R Z5259 u107 107),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2198,Z6358,Z2198,Z2198⟩,⟨Z3089,Z7238,Z3089,Z3089⟩⟩,⟨⟨(R u4 Z341 4),Z4507,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1476,Z5574,Z1476,Z1476⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6725,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3351,(R Z7435 u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z680 78),Z4648,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1814,Z5751,Z1814,Z1814⟩,⟨Z2707,Z6917,Z2707,Z2707⟩,⟨Z3677,Z7620,Z3677,Z3677⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5111 u86 86) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1979,Z6034,Z1979,Z1979⟩,⟨Z2871,(R Z7037 u74 74),Z2871,Z2871⟩,⟨Z3860,(R Z7788 u31 31),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4246,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5291,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2282 106),Z6442,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7272,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4538 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5661,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2583,(R Z6802 u110 110),Z2583,Z2583⟩,⟨Z3417,(R (R Z7460 u31 31) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z718 15),(R Z4694 u120 120),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1851 68),(R (R Z5813 u107 107) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z6943,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3729,(R Z7657 u31 31),Z3729,Z3729⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5144 u86 86) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2021,(R Z6114 u74 74),Z2021,Z2021⟩,⟨(R u57 Z2928 57),(R Z7107 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3883,Z7824,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4158 u86 86),(R Z7852 u64 64),(R u65 Z22 65)⟩,⟨Z1100,(R (R Z5183 u86 86) u120 120),Z1100,Z1100⟩,⟨(R Z2056 u48 48),Z6206,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2973 121),Z7176,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4409,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1375 91),Z5527,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6533 u31 31),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7306 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4608 u107 107) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1689 65),Z5699,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,Z6866,Z2660,Z2660⟩,⟨Z3538,(R Z7487 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z887,(R Z4720 u120 120),Z887,Z887⟩,⟨(R u117 Z1911 117),(R Z5857 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2757 53),(R Z6992 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3784,(R Z7698 u31 31),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4181 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1163,(R Z5231 u120 120),Z1163,Z1163⟩,⟨(R u121 Z2128 121),Z6309,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3036 121),Z7200,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z289 15),Z4490,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R (R Z5555 u107 107) u120 120),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R (R Z2453 u79 79) u107 107),Z6630,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨(R u112 Z3296 112),(R Z7397 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z599,(R Z4634 u120 120),Z599,Z599⟩,⟨Z1771,Z5731,Z1771,Z1771⟩,⟨Z2679,Z6904,Z2679,Z2679⟩,⟨Z3616,(R Z7542 u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u91 Z952 91),(R Z5067 u86 86),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1957,Z5914,Z1957,Z1957⟩,⟨(R u53 Z2817 53),Z7022,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3829,Z7749,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4224,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u32 Z1202 32),Z5267,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2210,Z6377,Z2210,Z2210⟩,⟨Z3095,Z7246,Z3095,Z3095⟩⟩,⟨⟨(R u4 Z351 4),Z4511,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1496,Z5578,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6742 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3357,Z7441,Z3357,Z3357⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4678 u120 120),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1818,(R (R Z5792 u107 107) u120 120),Z1818,Z1818⟩,⟨Z2716,Z6925,Z2716,Z2716⟩,⟨Z3686,(R Z7634 u31 31),Z3686,Z3686⟩⟩,⟨⟨(R u4 Z990 4),(R Z5127 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1986,Z6058,Z1986,Z1986⟩,⟨(R Z2881 u64 64),(R Z7053 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3866,Z7797,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4252,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u26 Z1289 26),Z5301,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2299,Z6466,Z2299,Z2299⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7278,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4544,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5675 u107 107),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2600,Z6818,Z2600,Z2600⟩,⟨Z3462,Z7468,Z3462,Z3462⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4701,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u68 Z1859 68),Z5823,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z6953,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3737,(R Z7666 u64 64),Z3737,Z3737⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z5157 u86 86) u107 107),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2026,(R Z6129 u74 74),Z2026,Z2026⟩,⟨(R u121 Z2933 121),(R Z7115 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3930,(R (R Z7829 u64 64) u110 110),Z3930,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4167 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1130,(R (R Z5187 u86 86) u120 120),Z1130,Z1130⟩,⟨(R u112 Z2071 112),Z6238,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7182,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4413,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1384 91),Z5531,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u15 Z2414 15),Z6545,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3242,(R Z7342 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u4 Z557 4),(R Z4613 u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1700 65),Z5705,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R (R Z6880 u64 64) u110 110),Z2665,Z2665⟩,⟨Z3563,(R Z7503 u31 31),Z3563,Z3563⟩⟩,⟨⟨(R Z914 u90 90),Z4725,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1919,Z5861,Z1919,Z1919⟩,⟨(R u53 Z2761 53),(R Z7004 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3791,(R Z7702 u31 31),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4185 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1177,Z5247,Z1177,Z1177⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),Z6326,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨Z3072,Z7224,Z3072,Z3072⟩⟩,⟨⟨(R Z329 u79 79),(R Z4498 u120 120),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1430 91),Z5560,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 Z2488 112),(R Z6650 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3319,Z7424,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z614 15),Z4639,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1782,Z5742,Z1782,Z1782⟩,⟨Z2684,(R Z6908 u31 31),Z2684,Z2684⟩,⟨Z3633,(R Z7565 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u91 Z961 91),(R Z5071 u86 86),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1969,Z5970,Z1969,Z1969⟩,⟨(R u53 Z2821 53),(R Z7026 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3833,(R Z7758 u64 64),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4233,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5281 u107 107) u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2242,(R Z6398 u64 64),Z2242,Z2242⟩,⟨Z3099,Z7252,Z3099,Z3099⟩⟩,⟨⟨(R u68 Z365 68),Z4522,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1500,(R Z5582 u120 120),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6782,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3375,Z7447,Z3375,Z3375⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4684,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u4 Z1828 4),(R Z5802 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),Z6934,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3691,(R Z7642 u64 64),Z3691,Z3691⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5133 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2001,Z6077,Z2001,Z2001⟩,⟨(R Z2885 u64 64),(R Z7070 u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3875,Z7806,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4388 u107 107),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u26 Z1302 26),Z5305,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2320,(R Z6477 u110 110),Z2320,Z2320⟩,⟨(R Z3180 u64 64),(R Z7287 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4549,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1597 91),(R Z5679 u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2608,Z6826,Z2608,Z2608⟩,⟨Z3498,(R Z7473 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4706,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u68 Z1864 68),Z5827,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),Z6968,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3743,(R Z7674 u110 110),Z3743,Z3743⟩⟩,⟨⟨(R u117 Z1062 117),(R (R Z5163 u86 86) u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,(R Z6145 u74 74),Z2030,Z2030⟩,⟨(R u121 Z2938 121),(R (R Z7136 u64 64) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3954,Z7834,Z3954,Z3954⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27789 ok27789)
