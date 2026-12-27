import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s25284 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135007170716205110) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468875) (lf 1080962874132398132) (lf 3154468875) (lf 3154468875)) (node (lf 1080978823225868432) (lf 1130507971886301232) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523800663) (lf 720660606801412122) (lf 8523800663) (lf 8523800663))) (node (node (lf 5167751181) (lf 126452897726560) (lf 5167751181) (lf 5167751181)) (node (lf 12148170899) (lf 1135009369000935482) (lf 12148170899) (lf 12148170899)) (node (lf 139103053766861) (lf 8191147079233580695564) (lf 139103053766861) (lf 139103053766861)) (node (lf 3244301) (lf 855775192826740774) (lf 3244301) (lf 3244301))) (node (node (lf 3825410071) (lf 7896125292435443646508) (lf 3825410071) (lf 3825410071)) (node (lf 8389107765) (lf 1144034160575987796) (lf 8389107765) (lf 8389107765)) (node (lf 13282160193960348811304) (lf 990888684574605326) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3473755)) (node (node (lf 10551960982613441822734) (lf 119852807913518) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14027399365) (lf 1022408384273760268) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 7674701299961603538964) (lf 8523735087) (lf 8523735087)) (lf 1026915281966759980))) (node (node (node (lf 106501) (lf 1135009369605242938) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651620) (lf 8855274924974350483510) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308436063486509076) (lf 124809335308356) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16443580633) (lf 990899680496353306) (lf 16443580633) (lf 16443580633))) (node (node (lf 5435957261) (lf 1135033558995271782) (lf 5435957261) (lf 5435957261)) (node (lf 134152566751396) (lf 1144016568389992506) (lf 134152566751396) (lf 134152566751396)) (node (lf 8523604059) (lf 7674737324360576057356) (lf 8523604059) (lf 8523604059)) (node (lf 3440943) (lf 1044931877553012784) (lf 3440943) (lf 3440943))) (node (node (lf 483355) (lf 9298140892434703007788) (lf 483355) (lf 483355)) (node (lf 140200551866551) (lf 8486484176279750525014) (lf 140200551866551) (lf 140200551866551)) (node (lf 909387) (lf 675621311992741908) (lf 909387) (lf 909387)) (lf 3178857)) (node (node (lf 1351717) (lf 1080989262411497518) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 1022408384810631188) (lf 14698504387) (lf 14698504387)) (node (lf 132507191877809) (lf 7010456384819777716246) (lf 132507191877809) (lf 132507191877809)) (lf 119855693643822))) (node (node (node (lf 79791760605869320014184452) (lf 1144026464598868044) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062944631225090188) (lf 1144014369366638646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 666609714691473420) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 972865486348320800) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 1026915279751725100) (lf 10403094675) (lf 10403094675)) (node (lf 855784546461073558) (lf 8043744298613848326220) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 843875) (lf 6124994650483552600078) (lf 843875) (lf 843875)) (node (lf 3309881) (lf 122060555403320) (lf 3309881) (lf 3309881))) (node (node (lf 4093861901) (lf 819754091852234798) (lf 4093861901) (lf 4093861901)) (node (lf 55531042054213) (lf 1144034160576036954) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859755) (lf 8191075026037589147668) (lf 1859755) (lf 1859755)) (lf 3252619)) (node (node (lf 1368103) (lf 9371765743541136310324) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 124804636573718) (lf 121509793800333) (lf 121509793800333)) (node (lf 111830139851395718072385586) (lf 7010501420816051503126) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 819754097288069172))) (node (node (node (lf 7379454317793767374980) (lf 1135024762768031830) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686313) (lf 9372026953419035902006) (lf 11879686313) (lf 11879686313)) (node (lf 12765696389844703002698) (lf 7010483400919983849484) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8523849825) (lf 90163980468260) (lf 8523849825) (lf 8523849825))) (node (node (lf 810731505810817156) (lf 8043600165833586163756) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911276715) (lf 9371972922318135263308) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003056068993060733092) (lf 8191048001141289992206) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375445) (lf 7674737355146901635140) (lf 3375445) (lf 3375445))) (node (node (lf 6375612439) (lf 918836583665713198) (lf 6375612439) (lf 6375612439)) (node (lf 8486466154191170060422) (lf 1144046255204073568) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177957) (lf 990888684977258516) (lf 16175177957) (lf 16175177957)) (lf 3506559)) (node (node (lf 7046766629) (lf 981883680853753908) (lf 7046766629) (lf 7046766629)) (node (lf 1071978771065159878) (lf 138003474546720) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9224480056518695862450) (lf 855766396733718550) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 837769595174993974)))) (node (node (node (node (lf 1597573) (lf 918836587625283642) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 9298185932829023305780) (lf 12550774955) (lf 12550774955)) (node (lf 6107619411) (lf 16846127160) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 8191075029336124031002) (lf 7986667575) (lf 7986667575))) (node (node (lf 918813498284261508) (lf 138547525812320) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824083) (lf 8486466146488078221370) (lf 12550824083) (lf 12550824083)) (node (lf 138553297944780) (lf 120955674755084) (lf 138553297944780) (lf 138553297944780)) (node (lf 3490077) (lf 7231979452087373643814) (lf 3490077) (lf 3490077))) (node (node (lf 5972893717) (lf 9298077842039919706156) (lf 5972893717) (lf 5972893717)) (node (lf 4228341815) (lf 138546787385428) (lf 4228341815) (lf 4228341815)) (node (lf 15638257865) (lf 855761998687207438) (lf 15638257865) (lf 15638257865)) (lf 3514795)) (node (node (lf 794657) (lf 138546787287086) (lf 794657) (lf 794657)) (node (lf 15638077641) (lf 1130511268005314572) (lf 15638077641) (lf 15638077641)) (node (lf 17114718439) (lf 990899680093700116) (lf 17114718439) (lf 17114718439)) (lf 1135001673023848492))) (node (node (node (lf 1155205) (lf 112159112200268) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307602444) (lf 7896125297933001785398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 47834326425623) (lf 138003474939984) (lf 47834326425623) (lf 47834326425623)) (node (lf 135256306680024) (lf 6125057710773940551712) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 9731956877) (lf 1135039056419192944) (lf 9731956877) (lf 9731956877)) (node (lf 134152566636692) (lf 9371972912422530613306) (lf 134152566636692) (lf 134152566636692)) (node (lf 17114587355) (lf 8560226075896518934540) (lf 17114587355) (lf 17114587355)) (node (lf 3244337) (lf 104457765879864) (lf 3244337) (lf 3244337))) (node (node (lf 120409073868947) (lf 1135001672419639340) (lf 120409073868947) (lf 120409073868947)) (node (lf 1556640) (lf 1026938369496318038) (lf 1556640) (lf 1556640)) (node (lf 614443) (lf 5903651739295679725588) (lf 614443) (lf 614443)) (lf 3441003)) (node (node (lf 88253503491431971867082756) (lf 1135033558256893998) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 137998641889300) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789224625) (lf 6125039690877872898070) (lf 132506789224625) (lf 132506789224625)) (lf 125353251864622))) (node (node (node (lf 1384583) (lf 125353251864660) (lf 1384583) (lf 1384583)) (node (lf 34637904994319) (lf 8412697182392592056374) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191327264458147414166) (lf 6124994649384040972300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105000128748) (lf 990900780410650656) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12013723795) (lf 6862999537914772619308) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220062870) (lf 9298122895628379537484) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1859747) (lf 7010438366023221690382) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 936857579513495612) (lf 3473723) (lf 3473723))) (node (node (lf 4093812749) (lf 1026919677798285358) (lf 4093812749) (lf 4093812749)) (node (lf 8412634141899923931268) (lf 9371972930014716657754) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023323630321834) (lf 7010501419716539875348) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375485)) (node (node (lf 127005875298467) (lf 8043618184630142189620) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707800064226900869260) (lf 124804905009178) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007251) (lf 7010510428015306260502) (lf 2007251) (lf 2007251)) (lf 98964972666932))) (node (node (node (lf 10403029131) (lf 119855827910746) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 8043699252721969889338) (lf 16174686377) (lf 16174686377)) (node (lf 104576584825607806998102042) (lf 738667308729532428) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3416479) (lf 855774093315112996) (lf 3416479) (lf 3416479))) (node (node (lf 5838675991) (lf 9297978762848117375020) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078618) (lf 9298239989218691383372) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108203214782563847118798918) (lf 720654009731645454) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 999920078051590232) (lf 3490133) (lf 3490133))) (node (node (lf 1812127759) (lf 102261024309294) (lf 1812127759) (lf 1812127759)) (node (lf 5973286983) (lf 9371981942711529554020) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 855765297222058004) (lf 16980484325) (lf 16980484325)) (lf 94567060062252)) (node (node (lf 11342766245) (lf 1080962874132299828) (lf 11342766245) (lf 11342766245)) (node (lf 1071978771065127054) (lf 124805576097828) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389566517) (lf 7674701301061115166742) (lf 8389566517) (lf 8389566517)) (lf 963870384741597238)))) (node (node (node (node (lf 1204363) (lf 981886982408585274) (lf 1204363) (lf 1204363)) (node (lf 837764100167843978) (lf 9371981916323250487348) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698569923) (lf 124807857881148) (lf 14698569923) (lf 14698569923)) (node (lf 2023607) (lf 7010555466210603302938) (lf 2023607) (lf 2023607))) (node (node (lf 3154255887) (lf 1035953267681312868) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286629) (lf 8486484160886587736122) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332690034775) (lf 936825693676208140) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522847) (lf 8191291208715307974694) (lf 3522847) (lf 3522847))) (node (node (lf 10268893333) (lf 1080958476085788716) (lf 10268893333) (lf 10268893333)) (node (lf 8523341883) (lf 1144039658134208596) (lf 8523341883) (lf 8523341883)) (node (lf 16175145161) (lf 990896381156114446) (lf 16175145161) (lf 16175145161)) (lf 3457381)) (node (node (lf 2885984291) (lf 1135024762163740718) (lf 2885984291) (lf 2885984291)) (node (lf 6107537483) (lf 1022407284896333838) (lf 6107537483) (lf 6107537483)) (node (lf 62129856913489) (lf 8560226080294565445652) (lf 62129856913489) (lf 62129856913489)) (lf 98964972404782))) (node (node (node (lf 122887) (lf 1026932874152804428) (lf 122887) (lf 122887)) (node (lf 97318390243469) (lf 8486421108292781178934) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215052822) (lf 5682236762817187397644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1024123) (lf 747685503100567584) (lf 1024123) (lf 1024123))) (node (node (lf 10805715085) (lf 1144052852743716988) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930775) (lf 9298239979323086733370) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510338137) (lf 5534689832924518449166) (lf 6510338137) (lf 6510338137)) (node (lf 3424565) (lf 936853181466918968) (lf 3424565) (lf 3424565))) (node (node (lf 119859250946194) (lf 9298185928430976794668) (lf 119859250946194) (lf 119859250946194)) (node (lf 13356277955) (lf 8855464093750886432854) (lf 13356277955) (lf 13356277955)) (node (lf 2056429) (lf 990876590349172756) (lf 2056429) (lf 2056429)) (lf 3457393)) (node (node (lf 99517413531813) (lf 1144052852273938478) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124496039062568972) (lf 1130512368053829652) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1085498367650955440) (lf 7010483406417541988374) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 131950455947310))) (node (node (node (lf 1384581) (lf 138547391594580) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122137102) (lf 1135007169977778230) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798001593970114710) (lf 8191029985643268849676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800687) (lf 747687702123823140) (lf 8523800687) (lf 8523800687))) (node (node (lf 1220629) (lf 8043591158634331406380) (lf 1220629) (lf 1220629)) (node (lf 1405154423445192728) (lf 8855419052257054507084) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 57731139018789) (lf 8191029986742780477454) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 1044949469739221052) (lf 3547567) (lf 3547567))) (node (node (lf 1279055281267048460) (lf 837769590141796398) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 1630279) (lf 9372026973210245202010) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 747678906030800916) (lf 7584194637) (lf 7584194637)) (lf 3473789)) (node (node (lf 1035927981128999046) (lf 8855274923874838855732) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14966989003) (lf 138003474497562) (lf 14966989003) (lf 14966989003)) (node (lf 2023635) (lf 8191102048734865047574) (lf 2023635) (lf 2023635)) (lf 1026919680013271092))) (node (node (node (lf 11476787339) (lf 1080983766262743130) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 8855355991966666555450) (lf 3691421747) (lf 3691421747)) (node (lf 121510733373595) (lf 747674507984289804) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 999889283538452516) (lf 3383707) (lf 3383707))) (node (node (lf 118209782161559) (lf 7896044227642150830124) (lf 118209782161559) (lf 118209782161559)) (node (lf 33539064504365) (lf 1080981565829988436) (lf 33539064504365) (lf 33539064504365)) (node (lf 131407277777063) (lf 8191075022739054264334) (lf 131407277777063) (lf 131407277777063)) (lf 3473751)) (node (node (lf 6375563279) (lf 1144016568389681198) (lf 6375563279) (lf 6375563279)) (node (lf 7047028805) (lf 9298240003512342544486) (lf 7047028805) (lf 7047028805)) (node (lf 16980484269) (lf 855765297222090772) (lf 16980484269) (lf 16980484269)) (lf 837764097616855084)) (node (node (lf 15637749925) (lf 8855401024664405458996) (lf 15637749925) (lf 15637749925)) (node (lf 12396644407632368042000) (lf 1130511269615927332) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2072821) (lf 7969930271034297679894) (lf 2072821) (lf 2072821)) (lf 1026920779524898870)))) (node (node (node (node (lf 1597587) (lf 1026922978682372154) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 7527109351664846848054) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623812) (lf 127558583386172) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577781975) (lf 936833390257602586) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973581) (lf 1144039658604183652) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 1026922976333529146) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510338135) (lf 8191210129628363997196) (lf 6510338135) (lf 6510338135)) (node (lf 3457325) (lf 936845484885508144) (lf 3457325) (lf 3457325))) (node (node (lf 14563877013) (lf 8412679162496524402732) (lf 14563877013) (lf 14563877013)) (node (lf 8523341871) (lf 1135039055815114836) (lf 8523341871) (lf 8523341871)) (node (lf 893027) (lf 5903633724897170210836) (lf 893027) (lf 893027)) (lf 3408231)) (node (node (lf 11476983971) (lf 125351037239342) (lf 11476983971) (lf 11476983971)) (node (lf 13758980235) (lf 1022424877082640398) (lf 13758980235) (lf 13758980235)) (node (lf 7583965233) (lf 5903651740395191353366) (lf 7583965233) (lf 7583965233)) (lf 102263641554990))) (node (node (node (lf 1171591) (lf 1135019265344110668) (lf 1171591) (lf 1171591)) (node (lf 792728653582860428) (lf 981884780365381686) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881991) (lf 5682263784414951669772) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072827) (lf 972865486348288032) (lf 2072827) (lf 2072827))) (node (node (lf 14027071633) (lf 837764092583591980) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855638) (lf 1026932871938080844) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287299617) (lf 990873291411587086) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522871) (lf 120960238354488) (lf 3522871) (lf 3522871))) (node (node (lf 2214813709) (lf 9371981911925203976236) (lf 2214813709) (lf 2214813709)) (node (lf 1613893) (lf 9372081014206750490710) (lf 1613893) (lf 1613893)) (node (lf 2056431) (lf 7010483405318030360596) (lf 2056431) (lf 2056431)) (lf 3424627)) (node (node (lf 8412490009117514285188) (lf 819754094670823476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724033677) (lf 1022405086409916438) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 8191075027137100775446) (lf 958515) (lf 958515)) (lf 138547525812270))) (node (node (node (lf 1646737) (lf 117654187327493) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 9371972910223507357750) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564384969) (lf 693631312455745548) (lf 14564384969) (lf 14564384969)) (node (lf 1148555360443678942) (lf 7674638258362913259556) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5704687637) (lf 9297969755648862617644) (lf 5704687637) (lf 5704687637)) (node (lf 94905178124558541550665754) (lf 1080976068271931468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134705812644005) (lf 693632411967373326) (lf 134705812644005) (lf 134705812644005)) (node (lf 3490125) (lf 990899682912272446) (lf 3490125) (lf 3490125))) (node (node (lf 4228128795) (lf 1026920777309929518) (lf 4228128795) (lf 4228128795)) (node (lf 15503794375) (lf 1080990361923141728) (lf 15503794375) (lf 15503794375)) (node (lf 7315693613) (lf 8191102047635353419796) (lf 7315693613) (lf 7315693613)) (lf 3383707)) (node (node (lf 3288670247) (lf 8412634130898297126964) (lf 3288670247) (lf 3288670247)) (node (lf 14966988943) (lf 137999447195680) (lf 14966988943) (lf 14966988943)) (node (lf 2056371) (lf 82467399073814) (lf 2056371) (lf 2056371)) (lf 1135006071204577332))) (node (node (node (lf 7453250302387237781643) (lf 1144034161180262490) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 102261024522298) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 7231916387398939181068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 91263492096038) (lf 3260681) (lf 3260681))) (node (node (lf 7896026202252887867526) (lf 8486340038001930223660) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570860077) (lf 1026940568519524436) (lf 68723570860077) (lf 68723570860077)) (node (lf 8781695141208057757862) (lf 8191093037137563779086) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277145)) (node (node (lf 6375858191) (lf 1026932871938015278) (lf 6375858191) (lf 6375858191)) (node (lf 13490512069) (lf 666609717308719116) (lf 13490512069) (lf 13490512069)) (node (lf 8523751535) (lf 972858889278554132) (lf 8523751535) (lf 8523751535)) (lf 981879285692973100)) (node (node (lf 3154485291) (lf 8855419039062914973748) (lf 3154485291) (lf 3154485291)) (node (lf 16174948553) (lf 1022421580158320678) (lf 16174948553) (lf 16174948553)) (node (lf 16980549813) (lf 999920073622405142) (lf 16980549813) (lf 16980549813)) (lf 1080963975053443126))))) (node (node (node (node (node (lf 1138821) (lf 1144014369836744758) (lf 1138821) (lf 1138821)) (node (lf 3959775267) (lf 1135006070466150452) (lf 3959775267) (lf 3959775267)) (node (lf 1728595) (lf 138003474677808) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 7010483408616565243930) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017446539126980612) (lf 131950321729632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 1144016568389894202) (lf 12550856883) (lf 12550856883)) (node (lf 138553297944780) (lf 8560081960708442816524) (lf 138553297944780) (lf 138553297944780)) (node (lf 3195157) (lf 882796790993616934) (lf 3195157) (lf 3195157))) (node (node (lf 5972893719) (lf 8043699245025388494892) (lf 5972893719) (lf 5972893719)) (node (lf 8389107757) (lf 125351037239380) (lf 8389107757) (lf 8389107757)) (node (lf 15638257893) (lf 78069352562702) (lf 15638257893) (lf 15638257893)) (lf 3490139)) (node (node (lf 1318945) (lf 6443139118) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 124803965452300) (lf 14564270277) (lf 14564270277)) (node (lf 16175194343) (lf 7969849205141493235732) (lf 16175194343) (lf 16175194343)) (lf 1035922481221517356))) (node (node (node (lf 172037) (lf 1135009369739460666) (lf 172037) (lf 172037)) (node (lf 90673421184014633310388236) (lf 9297996782744185028662) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1761367) (lf 138003474841668) (lf 1761367) (lf 1761367)) (node (lf 135256306680024) (lf 990906277566218266) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 3288604689) (lf 1144040758115811430) (lf 3288604689) (lf 3288604689)) (node (lf 134152566751380) (lf 8486529196882861523002) (lf 134152566751380) (lf 134152566751380)) (node (lf 8523604055) (lf 7969885229540465754124) (lf 8523604055) (lf 8523604055)) (node (lf 3457327) (lf 990906279042613296) (lf 3457327) (lf 3457327))) (node (node (lf 745499) (lf 9371927868729675431980) (lf 745499) (lf 745499)) (node (lf 139650796044470) (lf 8855419057754612645974) (lf 139650796044470) (lf 139650796044470)) (node (lf 909355) (lf 7010438369321756573716) (lf 909355) (lf 909355)) (lf 3342697)) (node (node (lf 29140078338083) (lf 1135032458745249838) (lf 29140078338083) (lf 29140078338083)) (node (lf 14698504331) (lf 124804502323220) (lf 14698504331) (lf 14698504331)) (node (lf 132507057856721) (lf 7674539171474529533974) (lf 132507057856721) (lf 132507057856721)) (lf 119855827861550))) (node (node (node (lf 1106053) (lf 119855693643860) (lf 1106053) (lf 1106053)) (node (lf 1062946280693858444) (lf 8855401025763917086774) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804250415255) (lf 7010429357724455305228) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566525) (lf 120957016965152) (lf 8389566525) (lf 8389566525))) (node (node (lf 12013707411) (lf 1135001672419229740) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 963882476886474828) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876195) (lf 6493929531958414721038) (lf 1876195) (lf 1876195)) (node (lf 3359035) (lf 120959030247484) (lf 3359035) (lf 3359035))) (node (node (lf 2214764557) (lf 837768490630152238) (lf 2214764557) (lf 2214764557)) (node (lf 55531042086981) (lf 8486529214475047567450) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056395) (lf 6125057704176870785044) (lf 2056395) (lf 2056395)) (lf 3449251)) (node (node (lf 56628003282983) (lf 7527109350565335220276) (lf 56628003282983) (lf 56628003282983)) (node (lf 130306960629901) (lf 1022424877619511318) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023669) (lf 990882088041611286) (lf 2023669) (lf 2023669)) (lf 837768495663366196))) (node (node (node (lf 1006739467) (lf 1135024762902249558) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 9372080996614564446262) (lf 11879686289) (lf 11879686289)) (node (lf 12765696389844703002650) (lf 990879888347234316) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8523751521) (lf 855774093315080228) (lf 8523751521) (lf 8523751521))) (node (node (lf 98966046916740) (lf 819749696624312364) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015911276699) (lf 8855473095452583051340) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074083391570215076) (lf 6125039686479826386958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391829) (lf 999920076709412932) (lf 3391829) (lf 3391829))) (node (node (lf 4228128783) (lf 102260219002926) (lf 4228128783) (lf 4228128783)) (node (lf 1646665) (lf 1144052852273938528) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 8191147083631627206676) (lf 16980517101) (lf 16980517101)) (lf 3539327)) (node (node (lf 3825606697) (lf 98962489638964) (lf 3825606697) (lf 3825606697)) (node (lf 999913480043151502) (lf 1130525562998865952) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2007157) (lf 936831191234347030) (lf 2007157) (lf 2007157)) (lf 837769595309211702)))) (node (node (node (node (lf 1138823) (lf 102263507550266) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 9371972909123995729972) (lf 11611234443) (lf 11611234443)) (node (lf 14698602707) (lf 127558583386168) (lf 14698602707) (lf 14698602707)) (node (lf 2089207) (lf 738675005310926874) (lf 2089207) (lf 2089207))) (node (node (lf 918828891447050372) (lf 139646903238752) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6863008549520194945170) (lf 8855401027962940342330) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138553297944780) (lf 999876089398886412) (lf 138553297944780) (lf 138553297944780)) (node (lf 3522845) (lf 7674701309857208188966) (lf 3522845) (lf 3522845))) (node (node (lf 3825475609) (lf 9371864818334892130348) (lf 3825475609) (lf 3825475609)) (node (lf 69823216705591) (lf 139646433230932) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257833) (lf 936826793187835918) (lf 15638257833) (lf 15638257833)) (lf 3375461)) (node (node (lf 6509830169) (lf 139646433132590) (lf 6509830169) (lf 6509830169)) (node (lf 15638143177) (lf 1022399588314824718) (lf 15638143177) (lf 15638143177)) (node (lf 1958119) (lf 8191237155624174780436) (lf 1958119) (lf 1958119)) (lf 1135001673158066220))) (node (node (node (lf 1220741) (lf 981896877879017548) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 8043699250522946633782) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 1130525566220091472) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510681304) (lf 738678303577374752) (lf 16510681304) (lf 16510681304))) (node (node (lf 10805715087) (lf 1135039056553410672) (lf 10805715087) (lf 10805715087)) (node (lf 1499191) (lf 8855473085556978401338) (lf 1499191) (lf 1499191)) (node (lf 17114587351) (lf 990910674673270796) (lf 17114587351) (lf 17114587351)) (node (lf 3260721) (lf 118753161871416) (lf 3260721) (lf 3260721))) (node (node (lf 120409073868939) (lf 1144008871808598060) (lf 120409073868939) (lf 120409073868939)) (node (lf 12752126112) (lf 1080981565830070358) (lf 12752126112) (lf 12752126112)) (node (lf 109412288176133264657432618) (lf 693635710233821204) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457387)) (node (node (lf 99517413499043) (lf 1144040757645852718) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124497688531386436) (lf 1130507970007253012) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1085498367919587536) (lf 6493974572352735019030) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 125353386082350))) (node (node (node (lf 1646727) (lf 126452763508820) (lf 1646727) (lf 1646727)) (node (lf 25841409253391) (lf 8855419040162426601526) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571222) (lf 675616913946230796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105000128732) (lf 990906277968871456) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14161207443) (lf 7527082324569524437036) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9371909871923351961676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 7305586271203111387150) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 120959567183932) (lf 3506491) (lf 3506491))) (node (node (lf 1279039888104259596) (lf 1080962874132037678) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 1026930679425286276) (lf 8855473103149164445786) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 7231862348601457147924) (lf 1941613) (lf 1941613)) (lf 3391869)) (node (node (lf 819747502366670982) (lf 837768493180338228) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8707854109071898132620) (lf 137999044542490) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007219) (lf 7674593214670058078230) (lf 2007219) (lf 2007219)) (lf 981883683739484212))) (node (node (node (lf 11476770955) (lf 1026940570734198874) (lf 11476770955) (lf 11476770955)) (node (lf 16174686353) (lf 918836585008037946) (lf 16174686353) (lf 16174686353)) (node (lf 122610379350227) (lf 7674584201973245181964) (lf 122610379350227) (lf 122610379350227)) (node (lf 3449251) (lf 936838887815741476) (lf 3449251) (lf 3449251))) (node (node (lf 5838659603) (lf 9371765739143089799212) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998013082) (lf 9372026965513663807564) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108203214782563847118798886) (lf 7010483402019495477262) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359063) (lf 1044957174105440350) (lf 3359063) (lf 3359063))) (node (node (lf 4228079639) (lf 1026922976333217838) (lf 4228079639) (lf 4228079639)) (node (lf 7047028807) (lf 9298240002412830916708) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 882786895388934164) (lf 15906676941) (lf 15906676941)) (lf 810742499852582956)) (node (node (lf 11879653543) (lf 1135006070466052148) (lf 11879653543) (lf 11879653543)) (node (lf 1071978770662473870) (lf 137999715631140) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852564565) (lf 7969849206241004863510) (lf 7852564565) (lf 7852564565)) (lf 981884783251111990)))) (node (node (node (node (lf 1335435) (lf 102263507648570) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 9298239976024551850036) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 124808529051708) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 990888685379911706) (lf 17114783975) (lf 17114783975))) (node (node (lf 3154239499) (lf 1080989263820882020) (lf 3154239499) (lf 3154239499)) (node (lf 33538930286613) (lf 8855419042361449857082) (lf 33538930286613) (lf 33538930286613)) (node (lf 69825498701915) (lf 972854491232043020) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 999920074696146982) (lf 3195173) (lf 3195173))) (node (node (lf 10805780631) (lf 1135001672419541036) (lf 10805780631) (lf 10805780631)) (node (lf 4228309039) (lf 1080990361923141716) (lf 4228309039) (lf 4228309039)) (node (lf 16175145129) (lf 7969930266636251168782) (lf 16175145129) (lf 16175145129)) (lf 3506533)) (node (node (lf 11208532131) (lf 119853210615854) (lf 11208532131) (lf 11208532131)) (node (lf 5167996939) (lf 1022408384407977998) (lf 5167996939) (lf 5167996939)) (node (lf 7584161873) (lf 990910675210141716) (lf 7584161873) (lf 7584161873)) (lf 100064484048942))) (node (node (node (lf 188423) (lf 1035940073407561804) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 8855355989767643299894) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610110882003) (lf 6124958620587021942796) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040507) (lf 990883188224344096) (lf 1040507) (lf 1040507))) (node (node (lf 11879456909) (lf 1144052852877934716) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 9372026955618059157562) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338129) (lf 5682263785514463297550) (lf 6510338129) (lf 6510338129)) (node (lf 3473717) (lf 972881979022753848) (lf 3473717) (lf 3473717))) (node (node (lf 119859250946186) (lf 9371972904725949218860) (lf 119859250946186) (lf 119859250946186)) (node (lf 14161584323) (lf 9298185951520720978006) (lf 14161584323) (lf 14161584323)) (node (lf 1941707) (lf 6051252713483388846100) (lf 1941707) (lf 1941707)) (lf 3482023)) (node (node (lf 125905692598437) (lf 6863008549512073887796) (lf 125905692598437) (lf 125905692598437)) (node (lf 12249124497688531337228) (lf 124809334915092) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1085497268139327664) (lf 7674566193072293806102) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 138546786975749))) (node (node (node (lf 1646725) (lf 139646433132549) (lf 1646725) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 1144014369366736950) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1777753) (lf 5903651734897633214476) (lf 1777753) (lf 1777753)) (node (lf 115457101795695841518534718) (lf 7010510435711887654948) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3556941843) (lf 810742497369554988) (lf 3556941843) (lf 3556941843)) (node (lf 1405154423310975000) (lf 9371927886321861476428) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 107598678076773038304280644) (lf 5903651735997144842254) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375437) (lf 120960775290940) (lf 3375437) (lf 3375437))) (node (node (lf 1279055281669701644) (lf 918834384642424878) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 56630687899719) (lf 9372081016405773746266) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194605) (lf 7010510426915794632724) (lf 7584194605) (lf 7584194605)) (lf 3506557)) (node (node (lf 1035927981061849222) (lf 9297996781644673400884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966988999) (lf 1022408385615937568) (lf 14966988999) (lf 14966988999)) (node (lf 2023603) (lf 792716001816215574) (lf 2023603) (lf 2023603)) (lf 1035926879268028468))) (node (node (node (lf 13624270987) (lf 1080983766396960858) (lf 13624270987) (lf 13624270987)) (node (lf 3959857203) (lf 9298077849736501100602) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 7010510422517748121612) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 990896382632509476) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 8043618180232095678508) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124085) (lf 1135024762163740756) (lf 4094124085) (lf 4094124085)) (node (lf 128108608413863) (lf 6125057700878335901710) (lf 128108608413863) (lf 128108608413863)) (lf 3490135)) (node (node (lf 4228046863) (lf 112155823800366) (lf 4228046863) (lf 4228046863)) (node (lf 5973352521) (lf 9372026979807314968678) (lf 5973352521) (lf 5973352521)) (node (lf 15906480301) (lf 882786895388966932) (lf 15906480301) (lf 15906480301)) (lf 837764097751072812)) (node (node (lf 15637815465) (lf 9371909858729212428340) (lf 15637815465) (lf 15637815465)) (node (lf 12396716473473078722576) (lf 1130525563267301412) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2007269) (lf 990906277297782806) (lf 2007269) (lf 2007269)) (lf 1026920779659116598)))) (node (node (node (node (lf 1597603) (lf 1035930177802911802) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 837769592691966006) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544182333624451366932) (lf 138003474792510) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781943) (lf 972862187813437466) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473615) (lf 1144039658738401380) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 1035930175722487866) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8523620447) (lf 7674728317161321299980) (lf 8523620447) (lf 8523620447)) (node (lf 3522861) (lf 972874282441343024) (lf 3522861) (lf 3522861))) (node (node (lf 14563942553) (lf 8855401020266358947884) (lf 14563942553) (lf 14563942553)) (node (lf 12819325111) (lf 1144046255204073556) (lf 12819325111) (lf 12819325111)) (node (lf 893003) (lf 6051207677487115059220) (lf 893003) (lf 893003)) (lf 3424615)) (node (node (lf 12013854883) (lf 131948912312366) (lf 12013854883) (lf 12013854883)) (node (lf 1663171) (lf 1022401787740766228) (lf 1663171) (lf 1663171)) (node (lf 111225344864161882050265136) (lf 6125012669280108625942) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 112159112134702))) (node (node (node (lf 1237127) (lf 1144026463994478597) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 100062001266742) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804653084887) (lf 5903624713299868942348) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089211) (lf 999887084515164192) (lf 2089211) (lf 2089211))) (node (node (lf 14027202705) (lf 918828887084220460) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730988573316399126) (lf 1080976068271833164) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288929) (lf 8191020979543525720078) (lf 6510288929) (lf 6510288929)) (node (lf 3211577) (lf 999913472794427448) (lf 3211577) (lf 3211577))) (node (node (lf 4093911067) (lf 9298239971626505338924) (lf 4093911067) (lf 4093911067)) (node (lf 55530505150531) (lf 1026940568519573594) (lf 55530505150531) (lf 55530505150531)) (node (lf 1958091) (lf 7674566191972782178324) (lf 1958091) (lf 1958091)) (lf 3473779)) (node (node (lf 8412526037914533249156) (lf 8412535051706494795828) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306960662733) (lf 1022407285433204758) (lf 130306960662733) (lf 130306960662733)) (node (lf 974931) (lf 6125057705276382412822) (lf 974931) (lf 974931)) (lf 139646903238702))) (node (node (node (lf 1384601) (lf 117656670437462) (lf 1384601) (lf 1384601)) (node (lf 11215841098488869093392) (lf 8855473083357955145782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384921) (lf 990876589812301836) (lf 14564384921) (lf 14564384921)) (node (lf 1148555360443678910) (lf 7969786163542802956324) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 83418980840614172431630340) (lf 9371756731943835041836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 1144026463994642508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 128108474179749) (lf 7010456380421731205134) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539277) (lf 990906279982137406) (lf 3539277) (lf 3539277))) (node (node (lf 6375612443) (lf 1080963973643681838) (lf 6375612443) (lf 6375612443)) (node (lf 14430036163) (lf 1135033558256894048) (lf 14430036163) (lf 14430036163)) (node (lf 8389501005) (lf 792714902036152340) (lf 8389501005) (lf 8389501005)) (lf 3408255)) (node (node (lf 3825541159) (lf 8855355988668131672116) (lf 3825541159) (lf 3825541159)) (node (lf 14966939847) (lf 1022424878290599968) (lf 14966939847) (lf 14966939847)) (node (lf 1859795) (lf 936831191234314262) (lf 1859795) (lf 1859795)) (lf 1144013269854748677))) (node (node (node (lf 1155085) (lf 125353251864672) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 1026922976333430842) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956933029609626) (lf 7674638245168773726220) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 855775192826708006) (lf 3293449) (lf 3293449))) (node (node (lf 963870386017198214) (lf 8855274919476792344620) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8389107771) (lf 1035947767908483156) (lf 8389107771) (lf 8389107771)) (node (lf 9076870067985174806694) (lf 747675607227482126) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359067)) (node (node (lf 10551960982613844508694) (lf 1080976068271767598) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14027399367) (lf 1022398488668962828) (lf 14027399367) (lf 14027399367)) (node (lf 7584210991) (lf 120956211658772) (lf 7584210991) (lf 7584210991)) (lf 94566926254124)) (node (node (lf 3959791659) (lf 9298140896832749518900) (lf 3959791659) (lf 3959791659)) (node (lf 16174948497) (lf 1130507971215212582) (lf 16174948497) (lf 16174948497)) (node (lf 16443547829) (lf 6125039693076896153626) (lf 16443547829) (lf 16443547829)) (lf 1080963973643681799))))) (node (node (node (node (node (lf 1204357) (lf 1144014369970962486) (lf 1204357) (lf 1204357)) (node (lf 3959775243) (lf 1144013269855109172) (lf 3959775243) (lf 3959775243)) (node (lf 5839167571) (lf 15234203704) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7674566195271317061658) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552868493) (lf 131950455947360) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 963872581281824826) (lf 12282388627) (lf 12282388627)) (node (lf 14832845004) (lf 76969840934924) (lf 14832845004) (lf 14832845004)) (node (lf 3375389) (lf 936839987327369254) (lf 3375389) (lf 3375389))) (node (node (lf 2214797333) (lf 918828888426643500) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 126450683084884) (lf 1564735) (lf 1564735)) (node (lf 16175145191) (lf 120955808972814) (lf 16175145191) (lf 16175145191)) (lf 3539291)) (node (node (lf 270361) (lf 125351037141038) (lf 270361) (lf 270361)) (node (lf 15638012101) (lf 124803965485068) (lf 15638012101) (lf 15638012101)) (node (lf 17114734831) (lf 8191210134026410508308) (lf 17114734831) (lf 17114734831)) (lf 1035922481355735084))) (node (node (node (lf 303109) (lf 1144016568860000314) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651596) (lf 9371783759039157452854) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232775720983) (lf 1022439174357893188) (lf 52232775720983) (lf 52232775720983)) (node (lf 16510779624) (lf 990910675612794906) (lf 16510779624) (lf 16510779624))) (node (node (lf 5436088337) (lf 1144040758250029158) (lf 5436088337) (lf 5436088337)) (node (lf 1098977826827436180) (lf 8855464078357723643962) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967070935) (lf 7969930265536739541004) (lf 14967070935) (lf 14967070935)) (node (lf 3522863) (lf 8191327243009885143088) (lf 3522863) (lf 3522863))) (node (node (lf 6107389979) (lf 1026915279752134700) (lf 6107389979) (lf 6107389979)) (node (lf 12819243169) (lf 9298140915524447191126) (lf 12819243169) (lf 12819243169)) (node (lf 811083) (lf 990874391325884436) (lf 811083) (lf 811083)) (lf 3359083)) (node (node (lf 55528357437477) (lf 1144039658134208558) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 81370504724500) (lf 1679437) (lf 1679437)) (node (lf 132507057856689) (lf 990876590483390486) (lf 132507057856689) (lf 132507057856689)) (lf 8926265390))) (node (node (node (lf 1187975) (lf 8926265428) (lf 1187975) (lf 1187975)) (node (lf 34637904994343) (lf 9298122883533751631926) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609976533143) (lf 990873291277369356) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675347516) (lf 999887084515196960) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161191059) (lf 1144008871808188460) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161174) (lf 8412679180088710447180) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892579) (lf 675618013189423118) (lf 1892579) (lf 1892579)) (node (lf 3391803) (lf 999903577189630012) (lf 3391803) (lf 3391803))) (node (node (lf 4093911061) (lf 98961684070446) (lf 4093911061) (lf 4093911061)) (node (lf 125907840311491) (lf 8855464095949909688410) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056363) (lf 6493992585651732906004) (lf 2056363) (lf 2056363)) (lf 3187075)) (node (node (lf 56628003266595) (lf 837768492375031860) (lf 56628003266595) (lf 56628003266595)) (node (lf 8707854109071898132676) (lf 138003474464790) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056437) (lf 747680005273993238) (lf 2056437) (lf 2056437)) (lf 837768495797583924))) (node (node (node (lf 5033271307) (lf 1144031962157006934) (lf 5033271307) (lf 5033271307)) (node (lf 16174686381) (lf 918836584202731578) (lf 16174686381) (lf 16174686381)) (node (lf 12765696389844702937114) (lf 8191075021639542636556) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389533793) (lf 120957285367844) (lf 8389533793) (lf 8389533793))) (node (node (lf 98966248267908) (lf 8412535047308448284716) (lf 98966248267908) (lf 98966248267908)) (node (lf 105015911211163) (lf 9298194953222417596492) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 6493974567954688507918) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 990910679236673616) (lf 3424597) (lf 3424597))) (node (node (lf 6375612431) (lf 963872580610506798) (lf 6375612431) (lf 6375612431)) (node (lf 4899528773) (lf 8855473108646722584676) (lf 4899528773) (lf 4899528773)) (node (lf 16175177933) (lf 8560081965106489327636) (lf 16175177933) (lf 16175177933)) (lf 131950321729543)) (node (node (lf 7046832169) (lf 1026919677798547508) (lf 7046832169) (lf 7046832169)) (node (lf 1071971074081079438) (lf 1022408385884373028) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8389566565) (lf 120956345876502) (lf 8389566565) (lf 8389566565)) (lf 918834388467810358)))) (node (node (node (node (lf 1204359) (lf 102263641767994) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 8855473082258443518004) (lf 12550758563) (lf 12550758563)) (node (lf 14430134467) (lf 138001460478012) (lf 14430134467) (lf 14430134467)) (node (lf 2023655) (lf 7010510430214329516058) (lf 2023655) (lf 2023655))) (node (node (lf 918828891648401540) (lf 139647037456480) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 9298122885732774887482) (lf 1482805) (lf 1482805)) (node (lf 16913244364) (lf 855760899175579660) (lf 16913244364) (lf 16913244364)) (node (lf 3408159) (lf 7969849215037097885734) (lf 3408159) (lf 3408159))) (node (node (lf 5972959257) (lf 94564443127852) (lf 5972959257) (lf 5972959257)) (node (lf 4228341807) (lf 1035953265466703956) (lf 4228341807) (lf 4228341807)) (node (lf 16175145189) (lf 120955809005582) (lf 16175145189) (lf 16175145189)) (lf 3391845)) (node (node (lf 10805772432) (lf 117654187327534) (lf 10805772432) (lf 10805772432)) (node (lf 1663051) (lf 1022401787338113038) (lf 1663051) (lf 1663051)) (node (lf 2089199) (lf 8560172037099036901396) (lf 2089199) (lf 2089199)) (lf 1144008872278605868))) (node (node (node (lf 1351813) (lf 112159112298572) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 918834385984782390) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 124809469722718) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16376463576) (lf 738678303845810208) (lf 16376463576) (lf 16376463576))) (node (node (lf 11879456911) (lf 1144046255673950320) (lf 11879456911) (lf 11879456911)) (node (lf 31339772796951) (lf 9298194943326812946490) (lf 31339772796951) (lf 31339772796951)) (node (lf 139652943790294) (lf 8191327223218675843084) (lf 139652943790294) (lf 139652943790294)) (node (lf 3309873) (lf 14764441656) (lf 3309873) (lf 3309873))) (node (node (lf 102264984453258) (lf 8486529189186280128556) (lf 102264984453258) (lf 102264984453258)) (node (lf 12752126112) (lf 1135024762163822678) (lf 12752126112) (lf 12752126112)) (node (lf 1958125) (lf 693635710502256660) (lf 1958125) (lf 1958125)) (lf 3506539)) (node (node (lf 125905692565667) (lf 1135039055815114798) (lf 125905692565667) (lf 125905692565667)) (node (lf 12248998395249496195084) (lf 1022424877485293588) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1085498367919587504) (lf 720658407509721110) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 126452763508782))) (node (node (node (lf 1187973) (lf 131950321729620) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 9298140897932261146678) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076770979996205891734) (lf 7010438364923710062604) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105000063196) (lf 990910676015448096) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12013756563) (lf 810742496564248620) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 981896875395989580) (lf 31339772813353) (lf 31339772813353)) (node (lf 59930430971973) (lf 7674521152677973508110) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522875) (lf 972891874627551292) (lf 3522875) (lf 3522875))) (node (node (lf 1279055281669750804) (lf 1135006070465789998) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 1026932878448541828) (lf 9298194960918998990938) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584194661) (lf 990882087907393556) (lf 7584194661) (lf 7584194661)) (lf 3416479)) (node (node (lf 1035920284480454790) (lf 8412553066105004310580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854107422429315212) (lf 1022424877887946778) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 7969741119849947774998) (lf 2056439) (lf 2056439)) (lf 98964972765236))) (node (node (node (lf 13624254603) (lf 1026940570868416602) (lf 13624254603) (lf 13624254603)) (node (lf 1080961228892078224) (lf 8412634134196832010298) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122610379350171) (lf 7969732107153134878732) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 972867685371576356) (lf 3514795) (lf 3514795))) (node (node (lf 5838921751) (lf 7527109346167288709164) (lf 5838921751) (lf 5838921751)) (node (lf 1126002723126591642) (lf 9372081008709192351820) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 108203214782563297027211302) (lf 7674566188674247294990) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408215)) (node (node (lf 6375563287) (lf 1080966172666970158) (lf 6375563287) (lf 6375563287)) (node (lf 5436416069) (lf 9372026978707803340900) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 972858889278521364) (lf 15906676909) (lf 15906676909)) (lf 819749699107340332)) (node (node (lf 15637749927) (lf 1144013269855010868) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 1022421580024102948) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 990896381692985366) (lf 7852564533) (lf 7852564533)) (lf 100064484393014)))) (node (node (node (node (lf 1597579) (lf 102263641866298) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 9372026952319524274228) (lf 24741897609229) (lf 24741897609229)) (node (lf 981902380672499858) (lf 138002668585020) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114783959) (lf 84666422329370) (lf 17114783959) (lf 17114783959))) (node (node (lf 79174434898054) (lf 1135032459349426276) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339638464533) (lf 9298140900131284402234) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510338139) (lf 120955674787852) (lf 6510338139) (lf 6510338139)) (node (lf 3375405) (lf 96761050234928) (lf 3375405) (lf 3375405))) (node (node (lf 14563877015) (lf 1144008871808499756) (lf 14563877015) (lf 14563877015)) (node (lf 69823216672815) (lf 1135033558256894036) (lf 69823216672815) (lf 69823216672815)) (node (lf 8855486620552901755048) (lf 999920073085534222) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539301)) (node (node (lf 11476967587) (lf 1080983764853276718) (lf 11476967587) (lf 11476967587)) (node (lf 1679563) (lf 124804099702798) (lf 1679563) (lf 1679563)) (node (lf 7584161841) (lf 8191327227616722354196) (lf 7584161841) (lf 7584161841)) (lf 100064618266670))) (node (node (node (lf 319495) (lf 1080976069681348684) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 9298077847537477845046) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441748167) (lf 6493893502061884063756) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007707) (lf 990888685782564896) (lf 1007707) (lf 1007707))) (node (node (lf 14026940557) (lf 810742494416715820) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 9372080998813587701818) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338081) (lf 5903624714399380570126) (lf 6510338081) (lf 6510338081)) (node (lf 3408183) (lf 120959030247480) (lf 3408183) (lf 3408183))) (node (node (lf 981886983751221386) (lf 8855473077860397006892) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 9298239994716249522262) (lf 14161600707) (lf 14161600707)) (node (lf 1941675) (lf 720657307998093332) (lf 1941675) (lf 1941675)) (lf 3359091)) (node (node (lf 125906229502117) (lf 819754093865517108) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082829) (lf 1044959918052671508) (lf 114912724082829) (lf 114912724082829)) (node (lf 974965) (lf 7969714098252183502870) (lf 974965) (lf 974965)) (lf 138547391594542))) (node (node (node (lf 1253521) (lf 139646903238740) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 8486529194683838267446) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 6125012663782550487052) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310257855) (lf 792723698129174564) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3556974613) (lf 8486313016404165951532) (lf 3556974613) (lf 3556974613)) (node (lf 1531963) (lf 1026932871938179148) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 6125012664882062114830) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440973) (lf 999917870841004092) (lf 3440973) (lf 3440973))) (node (node (lf 2214813719) (lf 981884780365135918) (lf 2214813719) (lf 2214813719)) (node (lf 56630687883331) (lf 1080989262411497568) (lf 56630687883331) (lf 56630687883331)) (node (lf 8389501029) (lf 7231871355800711905300) (lf 8389501029) (lf 8389501029)) (lf 3539325)) (node (node (lf 1384489) (lf 9371783757939645825076) (lf 1384489) (lf 1384489)) (node (lf 16040730823) (lf 124805307629600) (lf 16040730823) (lf 16040730823)) (node (lf 2056419) (lf 7010555464011580047382) (lf 2056419) (lf 2056419)) (lf 1080962875541815348))) (node (node (node (lf 11476885643) (lf 1135026961791287386) (lf 11476885643) (lf 11476885643)) (node (lf 3557187619) (lf 9371864826031473524794) (lf 3557187619) (lf 3557187619)) (node (lf 122610245001371) (lf 7231871351402665394188) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 999920074561929252) (lf 3211529) (lf 3211529))) (node (node (lf 819738705199775878) (lf 837764095133827116) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 68723570860085) (lf 1144031961552699476) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870068535266394310) (lf 738668408241160206) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539287)) (node (node (lf 6375530511) (lf 981896874993221678) (lf 6375530511) (lf 6375530511)) (node (lf 7047094345) (lf 9372081023002843512934) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 891794094777925652) (lf 1957999) (lf 1957999)) (lf 918828890909671468)) (node (node (lf 1044931881915957412) (lf 981883681256456244) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027432137) (lf 1044959919126413348) (lf 14027432137) (lf 14027432137)) (node (lf 2007221) (lf 8191291199919214952470) (lf 2007221) (lf 2007221)) (lf 1035927978779656246)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080966174076698682) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 8412553067204515938358) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308436063486623764) (lf 1022425980218163268) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577650871) (lf 120956614311962) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957263) (lf 1080990363332509798) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593222676) (lf 1080966172667281466) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 69825364451415) (lf 990899679556829196) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359023) (lf 120958090706992) (lf 3359023) (lf 3359023))) (node (node (lf 972865490711134356) (lf 9371909854331165917228) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 17114325179) (lf 1144052852273938516) (lf 17114325179) (lf 17114325179)) (node (lf 892971) (lf 6124994653782087483412) (lf 892971) (lf 892971)) (lf 3457383)) (node (node (lf 12013887651) (lf 138546787385390) (lf 12013887651) (lf 12013887651)) (node (lf 1794251) (lf 1022405086275698708) (lf 1794251) (lf 1794251)) (node (lf 132507192074449) (lf 6493947550754970746902) (lf 132507192074449) (lf 132507192074449)) (lf 8926167086))) (node (node (node (lf 1368199) (lf 1144026464464650316) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 1080963973643927606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610110881943) (lf 6051198665889813790732) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 855771894291857440) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 94563637510188) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 1135019264605585484) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510223393) (lf 5682272792713718054926) (lf 6510223393) (lf 6510223393)) (node (lf 3227961) (lf 120960775290936) (lf 3227961) (lf 3227961))) (node (node (lf 1812111373) (lf 9372026947921477763116) (lf 1812111373) (lf 1812111373)) (node (lf 55531042021443) (lf 1080983764853325914) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958059) (lf 7969714097152671875092) (lf 1958059) (lf 1958059)) (lf 3506547)) (node (node (lf 8412526040113556504708) (lf 8855256909476329340980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301325) (lf 1130493676490096662) (lf 121510062301325) (lf 121510062301325)) (node (lf 974899) (lf 738672806019235862) (lf 974899) (lf 974899)) (lf 139647037456430))) (node (node (node (lf 1646745) (lf 117656804655190) (lf 1646745) (lf 1646745)) (node (lf 11216124826914795094032) (lf 9298194941127789690934) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311374549144) (lf 6125039685380314759180) (lf 119311374549144) (lf 119311374549144)) (node (lf 1148555360443547838) (lf 990888686051000356) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 810731505810817156) (lf 6863008545114027376684) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 8486529206778466173004) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003074085041039229124) (lf 7674539167076483022862) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244369) (lf 999920076306759742) (lf 3244369) (lf 3244369))) (node (node (lf 2214780943) (lf 1135007169977434158) (lf 2214780943) (lf 2214780943)) (node (lf 15503777987) (lf 1144040757645852768) (lf 15503777987) (lf 15503777987)) (node (lf 8389500973) (lf 792714902304587796) (lf 8389500973) (lf 8389500973)) (lf 3441023)) (node (node (lf 3288670245) (lf 9298077846437966217268) (lf 3288670245) (lf 3288670245)) (node (lf 16040845511) (lf 972865488697360416) (lf 16040845511) (lf 16040845511)) (node (lf 1859763) (lf 120956345843734) (lf 1859763) (lf 1859763)) (lf 1144013270325116980))) (node (node (node (lf 3020038157) (lf 125353386082400) (lf 3020038157) (lf 3020038157)) (node (lf 12550840499) (lf 1035930175722389562) (lf 12550840499) (lf 12550840499)) (node (lf 9224362949183415074970) (lf 7969786150348663422988) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 936839987327336486) (lf 3326217) (lf 3326217))) (node (node (lf 963870385950048390) (lf 9297996777246626889772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 1080983764853276756) (lf 4094074925) (lf 4094074925)) (node (lf 1908841) (lf 792711603769704462) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 10551960982613844508686) (lf 1135019264605519918) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14564270279) (lf 1022401787203895308) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 999880487445430292) (lf 8523735143) (lf 8523735143)) (lf 94564442800135)) (node (node (lf 3154468899) (lf 1026919677798645812) (lf 3154468899) (lf 3154468899)) (node (lf 132505178579145) (lf 138003474595878) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023543) (lf 6493974574551758274586) (lf 2023543) (lf 2023543)) (lf 1080963975187660854))))) (node (node (node (node (node (lf 1335429) (lf 918836587491065914) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 8855464075059188760628) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 16844816440) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 990879889286758426) (lf 7986798647) (lf 7986798647))) (node (node (lf 774698310208405636) (lf 138547391594592) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824099) (lf 8412679170193105797178) (lf 12550824099) (lf 12550824099)) (node (lf 16913244378) (lf 855760899175546892) (lf 16913244378) (lf 16913244378)) (node (lf 3440925) (lf 120957419618342) (lf 3440925) (lf 3440925))) (node (node (lf 3825410069) (lf 8855355984270085161004) (lf 3825410069) (lf 3825410069)) (node (lf 34638576148527) (lf 131948912312404) (lf 34638576148527) (lf 34638576148527)) (node (lf 132506789404873) (lf 999877188910514190) (lf 132506789404873) (lf 132506789404873)) (lf 3318163)) (node (node (lf 270353) (lf 131948912214062) (lf 270353) (lf 270353)) (node (lf 14564335817) (lf 1022424876948422668) (lf 14564335817) (lf 14564335817)) (node (lf 1974511) (lf 7305793440084505690132) (lf 1974511) (lf 1974511)) (lf 1080958477495304236))) (node (node (node (lf 565253) (lf 1144016568994218042) (lf 565253) (lf 565253)) (node (lf 90673421238057828838834188) (lf 918834385179476022) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48934106488855) (lf 138003474858054) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510779608) (lf 999920073890840602) (lf 16510779608) (lf 16510779608))) (node (node (lf 5436219409) (lf 1135039055815114757) (lf 5436219409) (lf 5436219409)) (node (lf 1098977826827436180) (lf 9298185936127558189114) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202699612375) (lf 990906276626694156) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211569) (lf 1044956071641022512) (lf 3211569) (lf 3211569))) (node (node (lf 6107389979) (lf 1080958476085887020) (lf 6107389979) (lf 6107389979)) (node (lf 1556656) (lf 9371927891819419615318) (lf 1556656) (lf 1556656)) (node (lf 811051) (lf 8191029990041315360788) (lf 811051) (lf 811051)) (lf 3391851)) (node (node (lf 55528894341157) (lf 1080990361923141678) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 124804502355988) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057660081) (lf 8191048005539336503318) (lf 132507057660081) (lf 132507057660081)) (lf 9060483118))) (node (node (node (lf 1253511) (lf 9060483156) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 981884780768084022) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061571270) (lf 8191020978444014092300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1139548161054703836) (lf 990896382364074016) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10403111059) (lf 6715425585324827770924) (lf 10403111059) (lf 10403111059)) (node (lf 1107986125593821334) (lf 8855401037858544992332) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1859779) (lf 675618013457858574) (lf 1859779) (lf 1859779)) (node (lf 3440955) (lf 936856480001851452) (lf 3440955) (lf 3440955))) (node (node (lf 4093911053) (lf 98962489376814) (lf 4093911053) (lf 4093911053)) (node (lf 918844288368394372) (lf 9298185953719744233562) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1663147) (lf 738671706776043540) (lf 1663147) (lf 1663147)) (lf 3219847)) (node (node (lf 56628540203047) (lf 7896044232040197341236) (lf 56628540203047) (lf 56628540203047)) (node (lf 8117504253868195217548) (lf 1022405086678351898) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007267) (lf 747680005542428694) (lf 2007267) (lf 2007267)) (lf 918833288956182580))) (node (node (node (lf 9597722763) (lf 119855693693018) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833297) (lf 7896125300132025040954) (lf 132503030833297) (lf 132503030833297)) (node (lf 12765696388194831515674) (lf 6125057699778824273932) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162371) (lf 999889283538419748) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 8855256905078282829868) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 9371981929517390020684) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57731273252903) (lf 720654009463209998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473749) (lf 1044956073788506192) (lf 3473749) (lf 3473749))) (node (node (lf 6375858209) (lf 981886979388424238) (lf 6375858209) (lf 6375858209)) (node (lf 5436416071) (lf 9298194966416557129828) (lf 5436416071) (lf 5436416071)) (node (lf 16175177901) (lf 81367887446036) (lf 16175177901) (lf 16175177901)) (lf 94566925844524)) (node (node (lf 7046897705) (lf 1035926877187506228) (lf 7046897705) (lf 7046897705)) (node (lf 1071978771065159822) (lf 124805576065060) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8389566549) (lf 999881586957058070) (lf 8389566549) (lf 8389566549)) (lf 100064484294710)))) (node (node (node (node (lf 1335431) (lf 963872583899070522) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 9298194940028278063156) (lf 12550758539) (lf 12550758539)) (node (lf 14430134419) (lf 124807723647036) (lf 14430134419) (lf 14430134419)) (node (lf 2023639) (lf 792718200839471130) (lf 2023639) (lf 2023639))) (node (node (lf 1171471) (lf 1035953267547095140) (lf 1171471) (lf 1171471)) (node (lf 33538661834789) (lf 981886979791339578) (lf 33538661834789) (lf 33538661834789)) (node (lf 1826911) (lf 882782497342455820) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 990896382766727206) (lf 3490079) (lf 3490079))) (node (node (lf 5973155865) (lf 1035922479140995116) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705583) (lf 1080989262411497556) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241449) (lf 999877188910546958) (lf 15638241449) (lf 15638241449)) (lf 3424613)) (node (node (lf 2617548835) (lf 1080981565829988398) (lf 2617548835) (lf 2617548835)) (node (lf 5167996995) (lf 1022405085873045518) (lf 5167996995) (lf 5167996995)) (node (lf 1974385) (lf 990906277163565076) (lf 1974385) (lf 1974385)) (lf 1144008872412823596))) (node (node (node (lf 1613957) (lf 112159246516300) (lf 1613957) (lf 1613957)) (node (lf 95119232770189) (lf 8412634131997808754742) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 138003609256030) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 747685502832132128) (lf 2056315) (lf 2056315))) (node (node (lf 14026940559) (lf 1144046255808168048) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930791) (lf 9371981919621785370682) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332690018385) (lf 999920072951316492) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 122052099407928) (lf 3375413) (lf 3375413))) (node (node (lf 119857170497674) (lf 8855464070661142249516) (lf 119857170497674) (lf 119857170497674)) (node (lf 1441952) (lf 1144031961552781398) (lf 1441952) (lf 1441952)) (node (lf 1941731) (lf 7674539170375017906196) (lf 1941731) (lf 1941731)) (lf 3285391)) (node (node (lf 125906229436579) (lf 1144046255204073518) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531386380) (lf 1130511268542185492) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1085498367919390896) (lf 720658407778156566) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 131950321729582))) (node (node (node (lf 1253509) (lf 131950455947348) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 1080963973644025910) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061472918) (lf 990874390789013516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 999920074293493792) (lf 2089087) (lf 2089087))) (node (node (lf 7748434236364146507923) (lf 7896017206044386557996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 8412697194487219961932) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 59930430971941) (lf 990874390923231246) (lf 59930430971941) (lf 59930430971941)) (node (lf 3350935) (lf 120960238354492) (lf 3350935) (lf 3350935))) (node (node (lf 1279055281669750796) (lf 1144013269854748718) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 1026932878649892996) (lf 9298239996915272777818) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8389533805) (lf 747678905762365460) (lf 8389533805) (lf 8389533805)) (lf 3441021)) (node (node (lf 8486322021408760414342) (lf 8486340042399976734772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854109071898083468) (lf 124809334964250) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023651) (lf 990883187553255446) (lf 2023651) (lf 2023651)) (lf 98965106982964))) (node (node (node (lf 10403045515) (lf 1035947770123173978) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 8486421110491804434490) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 8191093036038052151308) (lf 121510733439131) (lf 121510733439131)) (node (lf 3547567) (lf 120957285400612) (lf 3547567) (lf 3547567))) (node (node (lf 118207768879251) (lf 837764094328520748) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227823600260169882) (lf 117654187327572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407277777095) (lf 990879888481452046) (lf 131407277777095) (lf 131407277777095)) (lf 3424599)) (node (node (lf 4228079631) (lf 1135009369000722478) (lf 4228079631) (lf 4228079631)) (node (lf 5973286981) (lf 9372081021903331885156) (lf 5973286981) (lf 5973286981)) (node (lf 16980484301) (lf 120956211626004) (lf 16980484301) (lf 16980484301)) (lf 819749699241558060)) (node (node (lf 11879653541) (lf 963869282746941492) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192781) (lf 1022424878559035428) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852433461) (lf 990899680227917846) (lf 7852433461) (lf 7852433461)) (lf 100064618610742)))) (node (node (node (node (lf 1335443) (lf 1026922978548154426) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 9372080995515052818484) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933972254741) (lf 15235514428) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783927) (lf 855768595756941338) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187857) (lf 1135032459483644004) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 9371927876426256826426) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825498701911) (lf 999876089398919180) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440941) (lf 120958090674224) (lf 3440941) (lf 3440941))) (node (node (lf 10805780629) (lf 963864884700430380) (lf 10805780629) (lf 10805780629)) (node (lf 8523341879) (lf 1144040757645852756) (lf 8523341879) (lf 8523341879)) (node (lf 909421) (lf 5682272796012252938260) (lf 909421) (lf 909421)) (lf 3359079)) (node (node (lf 12013838499) (lf 1135026961187029038) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 1130507969604599822) (lf 14698520779) (lf 14698520779)) (node (lf 62129454063665) (lf 999920073488187412) (lf 62129454063665) (lf 62129454063665)) (lf 102263507337262))) (node (node (node (lf 581639) (lf 1135019265209892940) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 9371864823832450269238) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748119) (lf 990869992742436876) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 87964957212704) (lf 1007675) (lf 1007675))) (node (node (lf 11879587985) (lf 819749693805674540) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 112156629172300) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288977) (lf 666610814203101198) (lf 6510288977) (lf 6510288977)) (node (lf 3424567) (lf 120959432949816) (lf 3424567) (lf 3424567))) (node (node (lf 2214813717) (lf 9298194935630231552044) (lf 2214813717) (lf 2214813717)) (node (lf 8338874188302428700867) (lf 9372026971011221946454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958115) (lf 720657308266528788) (lf 1958115) (lf 1958115)) (lf 3391859)) (node (node (lf 6641602578041397330052) (lf 8043600170231632674868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121509793849485) (lf 1022401787874983958) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 990879889018322966) (lf 958547) (lf 958547)) (lf 138546786975751))) (node (node (node (lf 1384593) (lf 139646433132551) (lf 1384593) (lf 1384593)) (node (lf 26941189365777) (lf 8855464076158700388406) (lf 26941189365777) (lf 26941189365777)) (node (lf 12691792317210438467608) (lf 693631312187310092) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140203773386943) (lf 792723698397610020) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46732801155093) (lf 8855247897879028072492) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665770) (lf 1035940071327137868) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076771388835266596) (lf 6493947546356924235790) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457357) (lf 122060555403324) (lf 3457357) (lf 3457357))) (node (node (lf 2214813711) (lf 100062001020974) (lf 2214813711) (lf 2214813711)) (node (lf 14430052551) (lf 1144039658134208608) (lf 14430052551) (lf 14430052551)) (node (lf 7315693645) (lf 990883187419037716) (lf 7315693645) (lf 7315693645)) (lf 3359103)) (node (node (lf 2751782949) (lf 918833286473154612) (lf 2751782949) (lf 2751782949)) (node (lf 16040845521) (lf 124805307662368) (lf 16040845521) (lf 16040845521)) (node (lf 2056403) (lf 990888685111476246) (lf 2056403) (lf 2056403)) (lf 1135006071070359604))) (node (node (node (lf 13624369291) (lf 1135026961925505114) (lf 13624369291) (lf 13624369291)) (node (lf 3557187603) (lf 981886979388637242) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956933029675210) (lf 792710504258076684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 792724797909237798) (lf 3227913) (lf 3227913))) (node (node (lf 963853893275631750) (lf 8412553061706957799468) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124077) (lf 119853210615892) (lf 4094124077) (lf 4094124077)) (node (lf 9076870068535266394278) (lf 7010501416418004992014) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227993)) (node (node (lf 6375858199) (lf 112156629106734) (lf 6375858199) (lf 6375858199)) (node (lf 7047159881) (lf 9372081028500401651824) (lf 7047159881) (lf 7047159881)) (node (lf 7584211047) (lf 936830091722719252) (lf 7584211047) (lf 7584211047)) (lf 94566926155820)) (node (node (lf 1400875) (lf 8486484157588052852788) (lf 1400875) (lf 1400875)) (node (lf 16174948557) (lf 124805710315558) (lf 16174948557) (lf 16174948557)) (node (lf 16980549861) (lf 990910675344359446) (lf 16980549861) (lf 16980549861)) (lf 1080963973643681797)))) (node (node (node (node (lf 1089541) (lf 1080966174210916410) (lf 1089541) (lf 1089541)) (node (lf 90671650296583557193433100) (lf 8486340043499488362550) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12544308434414017740820) (lf 1022435875822960708) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577798361) (lf 999883785980313626) (lf 16577798361) (lf 16577798361))) (node (node (lf 3288473613) (lf 1135033558861054054) (lf 3288473613) (lf 3288473613)) (node (lf 99517749035156) (lf 1135009369001033786) (lf 99517749035156) (lf 99517749035156)) (node (lf 6376087639) (lf 8191237151226128269324) (lf 6376087639) (lf 6376087639)) (node (lf 3408175) (lf 999895880608219184) (lf 3408175) (lf 3408175))) (node (node (lf 1269787) (lf 8412697176895033917484) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 981902372954128470) (lf 17114325175) (lf 17114325175)) (node (lf 909411) (lf 675621311724306452) (lf 909411) (lf 909411)) (lf 3539303)) (node (node (lf 8338730055520019054755) (lf 139646433230894) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663115) (lf 1022407285298987028) (lf 1663115) (lf 1663115)) (node (lf 132507192074417) (lf 693636810013884438) (lf 132507192074417) (lf 132507192074417)) (lf 117656670355502))) (node (node (node (lf 1630343) (lf 1144026463994478599) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 1135007169977679926) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804250415303) (lf 666609714423037964) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 936836688792485920) (lf 2056379) (lf 2056379))) (node (node (lf 10134659219) (lf 981879282806931500) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 1144026463994544204) (lf 105015642841239) (lf 105015642841239)) (node (lf 827491) (lf 5903633721598635327502) (lf 827491) (lf 827491)) (node (lf 3277113) (lf 999917870841004088) (lf 3277113) (lf 3277113))) (node (node (lf 4093861909) (lf 9372080991117006307372) (lf 4093861909) (lf 4093861909)) (node (lf 55530505183301) (lf 1135026961187078234) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859787) (lf 990879888884105236) (lf 1859787) (lf 1859787)) (lf 3539315)) (node (node (lf 8412526040113757855876) (lf 9297978767246163886132) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 130306155323533) (lf 1022408384944848918) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 738672806287671318) (lf 679987) (lf 679987)) (lf 819754097153851444))) (node (node (node (lf 1646761) (lf 1080981567239487574) (lf 1646761) (lf 1646761)) (node (lf 11216124826914660876304) (lf 9298239977124063477814) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794139) (lf 720652910220017676) (lf 1794139) (lf 1794139)) (node (lf 8523849841) (lf 8191147092427720228900) (lf 8523849841) (lf 8523849841))) (node (node (lf 83572884127876) (lf 7527091331768779194412) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124557991190806554) (lf 8855464088253328293964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003074085041039229092) (lf 990876589946519566) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260753) (lf 1044956072580546622) (lf 3260753) (lf 3260753))) (node (node (lf 4228128791) (lf 1144014369366392878) (lf 4228128791) (lf 4228128791)) (node (lf 15503909063) (lf 1135039055815114848) (lf 15503909063) (lf 15503909063)) (node (lf 7315497005) (lf 7674638249566820237332) (lf 7315497005) (lf 7315497005)) (lf 3473791)) (node (node (lf 3825541157) (lf 9371864822732938641460) (lf 3825541157) (lf 3825541157)) (node (lf 14966907023) (lf 124809335013408) (lf 14966907023) (lf 14966907023)) (node (lf 1728691) (lf 999881586957025302) (lf 1728691) (lf 1728691)) (lf 1144013269854748679))) (node (node (node (lf 5167521805) (lf 126452763508832) (lf 5167521805) (lf 5167521805)) (node (lf 12148170915) (lf 1080966172667183162) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956382669815962) (lf 990888684440387596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195149) (lf 120957419585574) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 9371783753541599313964) (lf 1253401) (lf 1253401)) (node (lf 68723570810925) (lf 1135026961187029076) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454243941) (lf 7010555459613533536270) (lf 62129454243941) (lf 62129454243941)) (lf 3440987)) (node (node (lf 10551960982613844475918) (lf 1144026463994478638) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 15638012103) (lf 1022405085738827788) (lf 15638012103) (lf 15638012103)) (node (lf 7449927727) (lf 7231979442191768993812) (lf 7449927727) (lf 7449927727)) (lf 94567060471852)) (node (node (lf 3959808043) (lf 1035926877187604532) (lf 3959808043) (lf 3959808043)) (node (lf 132505178579089) (lf 124806381404208) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800679) (lf 720660606532976666) (lf 8523800679) (lf 8523800679)) (lf 1135007170581987382))))))
set_option maxRecDepth 524288 in
private def p25284 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22247f14ff997b216a45d485430a723fc47f18bd9092614e42a185a91fe22ea42898ff517c618f431d8ff788b612b2615cba917b216a42898ff517c618f431d84ad08b63f8a5f1cc2b097a2f8a7fac11b016e01827f8c039007e0f927f6c2f905ea1daa436c5cd0b8a21b45f5c50d0c492ea62e685390b8a14442d583870c45225e05c806090db2ea42e285cd0c4a144c2888beb10da225444b8fe290db18ec135886c97d72ea42e285cd0c4a144c28885390b5e2fac7f68c1583060cba5f5c895112e2fac0304c078b5e2fae05c832e97532f642868ba897b317342e28624975314e47f885af1fea17342e2862702360464132863b0bb217141518bd9009e016c31f81bf17520bd417f88f697b3282c33089fc975317642e282a3180e2f645d48c1517d612f414a89fc9feb14e47f885af009e016c2ec85cd0c7e1714553862702320a8c5048265126206fc1788beb180e0a545d44ff38b520cba7f8c5cd0b8a189431385a91fdf046c1974fed8b8a173431285110a2618f47f680b907fe120c5f04fed8c7621b644d86611fd521ae436886b00c13fae43d887d00c13fa678486b49fcf3f9c33b46f78dee3f9e3a086dc9137226444d80609fcb02bc03041338c7a18fc098c133002204c27f1c26b04d20182209cfcb08fa152420984110416081c00e4fe18c6a09e40938f1508c63f7e36686d10e093f7631d86130b12196a7e4c6091f911bbe3a186ee9f773eec32d4fdb817601827ecc6d10d993f5e399871c9ef718dc1858f7a9fab18dc13c830905ad3f4e1af84f49fa33c8c3a44fcf881212442304fcd8c6e049c24a84649f9714fc2ed847c9f9303b415d4fc78ac619227e2c08106860ec27e1c63f05060c6c1774f9d87ee0f92779c38500c13bbe31f8eef05da3bcc14382891f3919e633c80409ddf18fc2a3820d041e3bba7e0c7410d791b0638386c09f7f102421746718ce21a527dec5650b553eee2e982e69f731cac2954fb78b0a19627dac5671f330e741cf474b8c7e177c14382891f3211fa334c6690e951bee3ac86fa9f6716047974f1f8c7e04ac1d18f1f0c7e083c09582ec9f63016402e818c9ea3161c7a84f6b80823dac1694faf818e03f2227c455085d112622785d108910e7e2c3854887370e7c1cd801c9f5b13042764fab898a162c1af861909f53ea61ca8f909f4f185432c4c99993205247624fa583da07a426f4fa3898a13240e64fa18ce21c9429547038c8a14ac3a487590e4919b633687029f3f1d3437e4f9d87463e627cdc07702523e661d0801c9e433c8437e4f97803204ba7cacf890eb93e4e26384c900391b5e39986d69f2315cc7a84f8f898617dc2b484de9f1b023c1f246a5898615b47a8466f8cde1a927bec2831ef93e2e3508f898e861c6a7c3c1ff04993e160fc825904993e0e29e852d04753e0629e853905cd3dfe38e87330de13dc63298f7104993df629e853906360b9a7bdc27905ad3de60ff827905bd3dde08a80f49eeb1bec3ac874884a318cc3298f7104a13dce39986a29ee31a8c399875e9edf00f40e54f6d85a201047b5c6bf0cf31cbc33c42a9805a07a40c981ba853f0a7c2e582a89ed300f40f581ca88f3102c23c40c3818a030c2f04f6784fa0b9a7b2c0f50c3a03da7b1c27b05893d8601585f501c93d7e2e985df088d10ee219843b0bc13d760c981b9036e17ec1514f5b832606e27acc5f505453d5e01e820703993d562b585650a293d4e172819904213d4631f82090a913d3e2c58f4d872a152206ec0c101b93d2e0f182ce9e9304b409782e51e8f11d42a44f45872e15227a1c03f06fe01827a0c4c50c76184c2f04f3f810e02242b9823a810f00a404346938e8e1a4a79ec03d03d60742362c2df03021b143a6868c9e7718c479a846505b21bec2dc8f398ce23cde3a486449e6b18c436186cb0ce219b43a4870308c611942db851b0c893cce0d382fd0cd53cc631c85690bee1922797c6330c060c5c3294f2d8712018228cc5190c8a1d2433886c30e6a0b5c29385c08a33146428e85c105ae3cae39c87430d8d3ca605f80e29e4f18cc1888b131e16194a335c3430bd6020425f84d70e1e19ac34b86d51e0e14a41d84f2580aa1172791c7590d853c86334875a9e3f177c23f4eed9dda11fa78ec35b00393c1e2af8f069e3715c411f4f01897e17b42ac8f009e07036420e4b658ade1212506c4bf0aae0d0c210829509ad24d630e85e082972dcc24d866116e218e42f886490a6a15a42b8814b0ce21b0c3ab89350c722c4c5068aaa962718cc188812105ee07ec16d4a0d8c663c0c50682e70636296c4d386030b02194a506cb13126a2d9444e8287051209f450681bd01c63c6617e81a71e2303646a3414b8c7217c4324856916ca12fc2b889350ade2b8c2a585350d0a1c2c0c480810296047c0908aab05da2c4c13e8343141a069c2f584d6829717c40a7814b1e220bf40688aab141a09f41514f178706188a78ac12705bd3c462f886391e213c4e076817a9e230bdc49a85710c913c3e31e840b094a0e7423b4f0d8c7a102c252839d08fd3c2e3ad8f098e9a1b12783c081044d3c1613982d69e070c644d34f01834e135a77fc12703fe118c2df82de9dfb0e74205847e9df718d477cc40708c13bde31a812705b53bd63ac87569de711f42ef82ec9de302040a74eef88fa3bb620884130039) (q (ReplayFast.packedGroup 6 0x71c72845d9898a1762617c265041208f2614c61105060c6c3a382c51f46073428285830c5613d4220845c984f182c3a04c23897e1c2c34a84d50442306e27e82550b5930267308dbf0566394234cc7330d31300e0ff8f048bb3141430685d8980309541264bfd8a0a160c2d64bfb881212742314bf397e609cc4094bf390261e940ff82d697e32f8462f813d1c012f8609b814318b12f662aa85e90c6220943dd8bbd83fe09cc5d8c2d7175f3ce43614435886a17825c4c02b005a0a922a2cb890a89201e2fa88069713013c026818c8e2318dc0ff830705ad1ace38887330d6515162a28505113e00ac0148043000e00b402887b5039a2e245d885450a0a227c0158029005a2ebc01782a7112a151427e832f0bda12fc12a82650f1215640fc84d50e1e1d0c34b822105e20ca418d882097631f5c2fa8807175f1ffc0e38d4318ce050c7144ba98e1e1d0c34b4b89805600b45c4829f0fad2e2601782a7112a00a401681a70f122d4e132824290db13ac61582d6909714f42d748439ee61b22419cf2b0b81201e015802d04f60a9234ec7590d391e6e0d38be88efb171c2e786248e8f0c6c16145458a8a17d43eb8851005e0a9c44a802b005a03643a38d4b068620dc2c383f70b551d1e3eb81a70f12099435e47418b0a196a36ec02b005e35546c384e71b191af6014802d0b5a14f411e462f86360b122ecc58309ed15162a288b10c1618922a2c5870b5a221c31285fd0c1a183c308889f10c21ffc2be84970a8a1d7c39986a30afa095413287b50f120c540e381f9049915163198653062a1ed226ec6110c490a9e26185f30a1a1372051c0a3005200b45ec886d0a8a17642d4823d07ee141425f863d0c7618bc31f86bd0aae0a9c43a88b11042227c3c4839103f615f4295872b0e661c041c8888709263be442842a78aae13f425f863d0c7618bc31f85e5054e1b72394c7330e211af641e88370cc220b22ecc0a3005200bc5ec850509fa21b425f863d0c7618bc2a185390c7e16bc1e486bd0aaa179413285d90db91c9e3c686610ef51c0e3ee86610f991b76405877710522154425884305f207ec2be83910e0517662f2802b005a18f431d862f0bb218fc2e282a7107a20cc403877510561e6c2ff82f9080e0c3c28c8273054a1f1a153c5e50aaa00ac014802d005e12fc31785d90b8a0d0c2698b89175e2fc438787430e9e191410e8297054e1daa35ec255097e21d44588821113e20dc2ff857d04ca155c1c887890f6a07ec187852b0e521c9c3a1874d0e361a7c36e824f06a23e32051cbd90a262ea431e85cd0a72171405185af1fe22d4c35e848717c11b762be84e88cef1d0433b804087e70fcc7f380408d7b21b45ec80a31fe214e42d785050a2613f45d485cd0b8a163c1328fe301fe189c229845b022a046436e86bd0c7a121c60446dd899617642e282a3037d1af631e85d90b8a0a943a3863d0c7612f405286bd177a05842568bf28d7b132c25f863d0c761af41b3836d0dba0a544f78a0513ea27fc204857d093a2f8a36ecbaf17620cc41a546bd83be00941f986dd0e821af433b82d30082069c3be4b978e1e1d0c3a74b539fea189a3a3c48718510b2e3a687370b81028e43682cb17b22ea42e685c50146189a341c7470d0521e617a88f487f7236c17a88fe81470fec2d485050a26028a1b2c8a50cc22202051c63d07ee120c265834f10f2018407f845b0236045431d85d90b9a2e5c3308c23178a300c6048be1004e00cc0f180a306ca0b1c5a98a4106823db25cbcc23178a300c6048be101462e5c019836583c6009c0e881cd0556006c7b6836106ca309a5cbc5d90b9a0b1c5a98a2d068628ea5a9cbfd178a0acc60448798c7617642e685430a7218fc01d8039007a00fc16383eb16a6123c1918879172e223440a88470fde0c3c0ff84071fc12e5e01d85cd0bb200f4163863b0cc2306c5fe8c09055e201243cc63d0c7621a4330887896a71ef433087a685972f64282851309fa21b45d4853916a60b2c2d7432d9f821aa2165c5cd0b8a189c2ec862f0c7618f41658b97065a02bc030845b02362fec1fb8483180212d45f04c018c7a18ec5b18b3f093a2cb25fdc63d07ee0f642418c2e865b17342e28627065a1764317863b0c7a0b2c5cb85cd0b8a189c5fd863b0bb218fc1fd8061022a0b1c1914bfb8c7a18ec2a18539039a006c1fd806108b612b41b083ea972f12fc01d803d10ee22cc45082c70afa17fc3dc88011112071c2498f9509d50cb62e685c50c4e0b2c600832d023602e40308039007a2e5c5fd82470f710b2e18282cb1ffa018408d832c9ffb0c1405c832c85970c1431d85d90b9a18fc01d803d1166208c165830b10013fee1398279137d3fe63a186b69fef17b439cc7430e7217025a9c5cd0b8a2d4c3134f959f2a194a7bfc5ff0afa0f9c1f2848f06a2194c7ca84e898573f5c3644b5397b2144c2d48c2b175218ec4598ff516c62d4c31e826b1fee01825f1c605085a3dfc2744b538c7618f45a985430a722f8c2488b3907c20f9c22d80ad1e853fc62a185391fe119fe3a3867e98572f642d48513175218f42a185391ff22cfc43b8c2b091e125c59283e708b602b40304ff997b214145d48ff916b63fec22d8115165a12742ff857d0c7e2a7c12a862f0bb217341328929133a07ec1878f710382071c1638a509ff7) (ReplayFast.packedGroup 6 0x17d452b8a3d137a155420284d50b820a3c322471d8632128c5d8424b8496015c03985150be6319c4ad8a5b14861a36305862708a618ec32d83050cb2123c2bf84c10c6212a4525840917c60c741a88a2103fe049c3468463011e1c041f28733071a0e54395852b0ab628ca346c63b0c16196432d8667891e18c4333424b98ce1fe40308a5b148618144ad857f098218c431d860b00e6196432d850f091e12a41828a5714961554204868d063a023c1258a21024e118c38087330e3a1cac274852b06a20e341f2468d8c76182c32c865b091e18c452186678952292c204831d1442049c23186fd0e9a1a3460a817c8003199c0004c6794c219845274c5989fa01ce22e862a80e3025403880730a910cd61b084c7066a1782614c541041e08342f0840d881a103c00e4c23984638fc25b8e40984712f425d8ecc80f3150429f80791f25306e73b8e950566374a603c5c70b9e188a5f9c5f30a1a188a5ecc559034e08825dec60f0b0e13142828fd2976315fc2ff86529713099c351486d9dd639d42688ee2904b03c4163462d8c1e112c2e486268c5718ac2e1862c9037188408e47d3881e1eb23ddc1150c4d1eb622d844c8eaf161c1ca83e68e4b381c6db816919dd1b0e005800d025d1af66c48e21027a327235bc58707ee16ba351c587180d072e015802d053e072a2a2c76d0ece0c1c3b844ed898215fc3038bbc847b1e0c3b687670ee213042bf8607038e07fc43641cb814615140e58c270e06028c2a286b717b2072c613823d0f7619843d2423d8d6e08f41868c270632209211ecc270d6e1eb439241cb8a8a028c35b8bd90c6200bc1538043000e014418287570556072c2ec823d0f221f443e187d3097e07fc13c86a305ad08f60218051000e028c2a286b717b21d5c15581cb0bb20c14318802f054e08f427687a9102e223c0fc8c0309821a8e0e386070afe1b2439986a30e3a161c1268c1b09d513b62a280a30d6e2f643ab823d04e20c1431884ed17121e5a276c0a30a8a1adc5ec8757047a069c003855d0bd2010c02882ab03960c1431881f909da300c36187590b0e308a276c1a70bb215145ec802d18b2206a11ec04300a2001c15581cb0bb20c1435b8631005e0a9c11e87a9102e1e044478c0304ca13040e386070afe1b2435e873309fa1c74275423d84e217a418286b70c6200a4016855509da1d9c3cb8265047a07dc5d84bbd838e13aa276c04300a2001c15581cb0bb21adc2aa85e9060a18c45de85550bd20c14318802d1036071c303857f09da39425ecc029005a2d4c7f687c305fe1dc25ddc6c30eb22eea5d7c1071ed92e260fd88a305ad19c633886c28eaf0c1435b8631005e0a9c3ab8b890f221f443e185550bca07fc0908baf05b52e2618287ac91471b0c3ac8d8c8f5b1adc01782a70f5a198443d47e18b9210dc31347ad8aaa17a431887eb0e921d64361866117e51d5e3ab87dd063e1efa3abc3050c6200bc15385e90e4a0c7c3f087f10f26300c2aa8bae8e4b00bc1538bd911311ade35b86dd8bea09f45c446b7808601440038053009e30a40e585d9005a00a4617802f054e1adc61386dd0e4a1d5c17f87910fba1f4c18a81c71ca608746394757805600b43b3878d0ed61e0c18a81c71ca60a5c6a947258086014400381cb005200b401787250eae180c3d687910fa21f4c2c081f9062a12fc0e38e891ca631cc268821909d621fe7c5824c8f5b010c028800703961eb43d4888f062a1fa60e38e808f5b069c18b802d1cd11d5e01687bb0fba226445181a7038e0c4c72947258c6200b43b3878d0ed61e043c18581062a180c2f48555038e394c276c4ed0c891b760168029185e010c02880070396013400187f10f7e200c3c9876d0aaa069c0fc82ff0dba088404a83191ca6091c67b46dd85fe17942aa86310d361b443aa86448d6f010c028800700a6013c61481cb0bb200b40148c2f0c6200bc153804d000a000c182831d012a03d46c387250c061adc36e82ff0f221f4c2c081f9038e1d5c6dd8cf318ce05d410d8f708eaf07e42c08217043a3dc4624817518651b76180876a8d6f00bc153805300a2001c021804f185200b40148c2f0396176418e8d87060a18c436e87a90fa21e0444781f904e2071c3d685810c061d443a787490e661d0c3ac86a30d6e1d5c12987e905751eb62ae85e90fd51b7601782a700a601440038043009e30a40168029185e072c2ec831d1b0e180c18285550bca1b743d687910fa616040e38e5110fe1ccc3a887ea90ff07e425f8029005e1a8c38e824d09d608642688c748f5b180c182802d034e394471487ad0b0218c46c687590eae194c24d887e9c53180c182857d038e38a277cc4bf0e16135427e86249c5318c46c687590eae194c24d87a49b1b17942aa8bbb8c623cda36ec603060a176401687670ed61e0c2c081c71ca22e44276c271097e1d443a787330e861c7435b84ed09d60adc1a884fd09a20a5436e4b918bca15543f5c6310c891c960168029185e0c746c38005009e010c07a8003009a025431887f10f7e1e4c3b687f50aaa17942c082ff03f2069c2ff8587060a00b461187250eb22eec5c887570fd305d43294725897e0c1461187590e4a1d5c2958653071a123c25184a10a921fa43f582e51df9361e0218051000e072c01687bb0fba2264401878d11460bfc6a1c1a718b3))) (q (q (ReplayFast.packedGroup 6 0x3c1638e895a9df3198452f87f71df101ce527807300aa016c7828a610cc2297c2f886490ad215c428a826d1fde18aa782c07317c6296c5218605149e070c02d84c10c1612a42c68a4b0cb628f420484551de2297c77e8f310a293bc631a85e7063a288409384630dfe1b9439c841d04de09cc0688f5913792f8e03983e38c1e016c22d862b07c6189a3fdc0c702591fde1c8872e8ccf09cc16f44e983123bc21c7c4d308321ba438943559e4e28821a9c56f0902191a039c0730386293a0e2c48f03f903ae0ff80ea8387123c24d849914c22f8c52140eb85f61fac7e882da81d315bc326407380e6297c2f880eb0c9215bc20080b901760cba049c40907221182039ca5b12b615fc3fb87fb149e1984530860b0b1a196432d84ab09520c1418e8a4300e60e3c5258a210c0a13f4204812708c6199c3808705012602447eb869109d213ac1a98355038a070c074832f030605ea77fc1ef037d3bf62f886249df707cc28a4ef994663bb62b786489dd7098c130806098cf106462cc6e50dfd30be205847f0bc211440668e7697c718540c5424f860a0c7451082f50fd63f443a140eb81d6093c3fec6150956062a127ca61049e126c5274645818e03d2127c24f01d5103e2248447081e03d2127c95b14c20c6452d87ad0ebe1ca43078a3d049e14ae6338a5e87c717cc28a424f8be21924312854b0ad215bc27e8a57146617ac0bfc34309a503ae0bf8a5f049e03aa1c9c0b7031903ae0bf8a5f14b6256c53080fb0be203ac2968648840307fc16f417f948605fc24784a314c207f6305818a82ff18c40bf8a5b148618144ad857f09821ff43fb87fb0ff2319c305818b0b1a01cc25484fd03e614545258a4f00c217cc2048097015a189c2298be306a20d4c1aa83e5071a0e543978a330e021bfc336855b1fae1bbc29584eb1f7e08040fe81c301d10e3e30587fd0ff2163403984a90cb607cc525830500c20c741318a210e2e239a125c53b07c505fe3fe824b049e05fa12bc33106c1093e2f8860b08ba189a0c5c58d0cb105fe775895b14c2296c3fe824b01f603ae2f883191486128c3d6875f0c6615fc26086490a66152c2b785711466239c0fc872307260e3c62c81f90632128c3d687610d1e1d7c7eb8f730c0a15fc26087f70ff613ac2748c2f038a070c1a9808f049e095c52780e902fe12f40c5864481d303a407580010ce53bae3fe824b0a5a3b8e2f886489d9b0e4477d45458bda3be211ec545047930be3198f7e882718f42094c038c663dc2362c6370d892fee1868efe8a3318c428c4a0d8bda283238bc1fb0e2d01c601c807097c713045f14be186123f82128c58104a12ec631e8eec96a700b47ae482580523cfa3f0c63b1f7519ae2af866a8fa718dc78a471d8c661c723d6c63317611d6630788248e9b03bc3e947478ba21f823a2c14517c11d0e31b8c028e7f159c5a9473d8ace30ba39dc2830e8d1cce3198bfa8e63183c3d6472f8c6a3f3a386c57b1f091c261838f7881cb00a407242db8c6e0b6a269c4bf09a513a626084e8835300940d440838042020a06dc02301b513ae26084ea8dc71d3437146eb8e9a1c3233ec7590cf91b7e3ac86ea8d571cbc35546d18e5e1b7a35cc6d10d711a6e368869a8d231b44348468b8da21a2a379c7090de51ba638486e88db31c2436c468f8e121a3a344c7090d111c8e3998fb88e1f1ccc39846b18e861ac2372c7430dc91c1e3a1870e8d9f1b3c39146ad8e0e1ab2000c7450001170639f85c08e6b1cf42e0472d8e76170233ec7350b8114ae396852a808319f4020467b8cf6010233ac675008119ce33980408d9b1b3436887630ca51bf62508311024e0b642df863305b614a42de85230ca61d6c3a686fd08d10b5e31b82d685bf18dc16f42d98c6e0b6216ec63705b9194e319865288cb18d423244698c6a11a2230c63508c1118e31a846288cf18d423344d5897e135226bc4bf09ad3a262af8f329713159c5c44e7780763dda613c63b184d1d0631d87408eaf0fdc3ab46b78aca1ada051c639014539d631c8fc69ca718ec7db4e298c763e9a710c03b1ec936360f48f6e9b13130c7d24d8780763eba23cc63d08f133de31f8f6699e707a47ad4c7580ea3d4a06ec02b01b9073601e81cc839f00f40e741d3807a074a1b0c03f06c1197631d865c8cb718ec32d46598c7619620e8c03d03a106e601681b888f718f423d42ef8c7e0bba23fc63d08fd11de31e847688fb18f423e464b8c72192a045c029011502260148088833f13240cf4337898e0cda071c02b01c5037e01580de89f7131427d4c7380563ca207bc03b01ed03e601d80f881fb00ec07e40fb807603ea04ac03901290236014808c81c300ac07040f5807603d239bc02b01c9137e26184de89c3130c27044f9898a13e227bc4c509ed13d626284f4836f00b40db41bf805a06fa0ddc02d037506f601681bc869300bc1a44347805e0d1a1a6c02f06990d2e017834a869f00bc1a742e78c7e0b9a174c63f05d10bae31f82ea85db18fc17644e38986138a326c6390c99192631c86488c8f18e432342a78ac20a9a395c63d1f951c6e01e8fa28e2f0be4346c1271e6a3bda125ca5f0496163463346459eda376a125ca5f18b2296c521860512b615fc2608631049613ac38b87190e361d643a687430e161d2439b875d0e3a298434685e30be6) (ReplayFast.packedGroup 6 0x2cc4744891aa1632b1c55d89db215f03b481a50ad8236117402c818ca1572c1c56c8a0116aa3a2449350a996362bac50a8b6d1d1224f213ad0770412172c17641a384ea068c14d509d85120bb2718d06b08da38c484e90a916be2cd4300908d00e626b4849875d0dde03b42278b18a1534274718906b08da19845958601211a01cc4cd80ed21261d743ad86ef0cd22c1c202908b085e249c2298209214f0bb4852c5cb0ba6189a718d06b08d611b41758b77213a38c27aec4551eb9428e202841ca14302c40464e3196c242340398b370c1203b40c48e31142a40d458d4e31935e01cc31f827d0bea0bb42a08209041a178449e860d0606052c0e981c71b8e38c484fc11301f54276252906aa137162c0e484faa133162c2a4509780d204ba84ac0a9011941ae835848696cb2d943245093863242462c0865299d705a4675508f8bf209f4324853505d90bae3f082eaa06b1154202844f0bde036481a42eb863a121c23682eaa04b179c812508d85060c6c174508b86062f8e2f38be285d70ba417585d30a7a196a822c557208942261c883b0a10f036420f508594022d540d38926a10718448115081818e03da83fc1ff1ded41f614185e0a0f712dc1d5507983420ce427150778ae21922601c581180541d6141831b05cd41ce2b78ee2a0e3162c30c835f09e941be141831b05ce14d4771506d88be41ae5b28ee2a0d3069c2f684d4a0cf1984583506585ea1d0a831c27b1eb1418618d8328a0bf182c182865aa0bb15c477147e1863a3e043f08648a0b7185c18f90598b1a196a82bc5f10c4d41562fc8648a0a70c34828c1ff0fa5413e28e82dca09b09ec1504f7d824e0b72190c3210c2e3df432d504b88be121a824c123208f101c23150458686135a821c3911f9941067908464a07f071c7e445c18d721702794c5fb1e5140f617a8ffca07730a41765011824e404281cc6190bc1093e2c5824ea06f1494230501b8bd2157480d5035883a1b8c37650338ab62b62818c31d205f182c32e502d8c1a13ea77cc5f31df140ae3069022a053183c81143558bd20d527adcf5b0eb51bf679a86fca04f182c81150258ab61faa803c279200d408e2fa8626a04314f467b501f822203d280ec27d05d9406e17f87eaa03313043038738a02f0c0450a501586122aca809c4fd09ed404617d8ffca01f07ec17c8fd48cfb19f43a4500d84f23f22805c6f3085d305612a8c14a01303b4304844f880a113a803c27113a140162a3823ea00710242038af09f7f03b430484551f7d400607686091f7d3ffe13c82d89ffb3cd416c4ff1822a03ea7f7c313061225b27f3c0b107913f867f08a1305e62ac27f0c30105f627427e9c05700b606323f0c52d0a6a1f827c0c5c30b963e0432d4fcf9f9e0c0417e893a9f9f284c18188d6865b0cb412f4fcb80aa10027e3c12105b13eee08980f49f7306d47dbc56d09c53ebe2b5834a9f4f09cc16e4fa583f60b6a7bbc20905cd3dd613e85e0985f082467b4a4b80d6021a521c753147b1a240a7424f86be0f820e1c58b0b92170c1af84f50c42111a039ca4f038601cc127840f14c2198452f86390c1a17c42c58f7514960d4c5198a3d14860e74262840b06be30bc2234f7580e6093c2078a61147a198452f85f10386101c7768a3307223b3438086d71e6219247ba8a570a9612dc1a183aa881f184c2c48658849f01cc2078a4f049e17c452f424f8cc229841278fdc92b70d44216440f949e01cc4ad8a5f0b16123c51e8f7714c218347768a33081e1294521ca430c0211547988a571f470d0c2ab85eb080a106437386e10e521b7c269842d09fa0d4427a440f891e3bb451980730c1a162c52584ad1d9a0d7c38084f50e5213f4281840f14ad3dde51e8a4f12b6297c24784ab0952290c7bb8a4a9f2b19b42314f8d88a6189a7c2c12308c5256e2478a4f0cc229847ee84ab09520c741828a431496256c5108409024e07fc23187051fb20bec77b4f7f81b20c0420f87eb0dd21d4a7bcc0d9060235ea77cc60d0a061892127c5e30bea17c42f989bd14be295c2aa824f12b503ae09080ea8de71bcc39a4ef19fbe1bf2207c40f0c91296e0f68f6e881f17ac778435586021faa039c35503fa29842078a4f038601cc02e80590cc2297c2f883530c9228cc2b888e7031a02340c4808118c9103e5258635149e0d540398a5b098207f4530857d0cc2297c2f886490a9615bc2b88a3311ce0e441ab8a431df21c047bc872286af0174307845906ae103a7b3c5690bee191a778c54b0ade134c1a18a3286ab296c7788a610bfe15f40398a4f0cc2297c1aa8f669ef307e44ad43558be2298424785d30c1e12b432485350ae2239c325846d05da0d52778ca5b0956290c3028a4f091e13042548a4b1de2297c2f88a3d1eef102422a8f759e62192452b856f0bd628cc633c34318cd3dc603780949ecf17c477e8f658716189a778c4a914961024305858d0cb6123c51e84551de13d6e7cf8f5a9ebb101478146ad8d5a19ea7adc12308c93d4e78284649e7f0c4436686fc9e7309cc16c4f37834e1512799c0c301c13cae33d86ad04b905fe2ab817e98cf319c7664f29836a0a8278ac75b1f3e3b32782cf750fd52f8e2ae87ea80e72f8c5218a4f14b601cc0fe8a610cc2297c2f88f050eba1b9432485690ade295c5198a3d0686115420285eb0831)) (q (ReplayFast.packedGroup 6 0x5740b08d06a35f0a048d751d98c16394a8ebc12508c947562fc9076a39b475458191cd121a15742a98b09160e17dc73a51cda39a2c242a78b0704ca156c35b8ab6a39b47348eac54d0ab2155c583890d156e474e13286b69e433c8432951d184f63ca28e7c50d0be613728e6cf311605472e30d84faa39307bc0db42b785961ad415b51c7816a02328e2c5f309bd470e29983e6a383136c0dd51bf816646428dec0ad1ee146ee05a83bd217546e608d818ca36f046c86951b58372006c85e51b382ca331a8d8c60f08a130e60f98c3880ef01dc03a85489b1336240e651af84fe00728d6c587072a15942a451ab8252007244bc113112d46a613c82bb1fd20b5a7bac63f1ee9469e2b28757234b02b4038467d86aa09c433e51a38b92174431351a18892183c3a38446a33b17c43254f13a33a3c4a8cfc27d1eb1467634887631e5d0efe31e83bf00d21cac8ae519b8a0a18aa8c7d18f07894666141831b1eed06b60d6819e9f5f3ebc1e543c7878e0f2c2b5911a8c5f0a0c31750d98a9a43628cbc68f0ec146562e185d30545031608b80df2182031423e5193816246460348086a31f15cc04383c2a31b19e437c8456a317017c02d845c845f08bc2a45189859202228c3c02706da19e28c2c37d00c1460e1be811b08721172121c38b230108e611c85350485460608d9154a2ff0a047ac517d88da121a8bdc38506950dfe1bf8360a2f302c404451778162021a8bac33106f20d1a32ec38308b9185630a84ab0cb945ce256858d0c2e196a8b8c50d0ac216b28b7d0cd01ed02a603380a9011145b605f80f6a2d701a4412516981823cb28b3c005001a01828b2c003001601828afd15f01bd458e06180dea2c303848afcf6101854576035806d0a91456e1c38115087a117285ec3852179445e0f4911684cf159c1335159822a42028abc0a9010d455601480b100c108a610c8082843f087c28e82288d83045421e80f68cf719ec36082cea2a7031c73b4f2d8232037a792c0591e4930e605d8f2c8e8b1d1461c813b188145462fc85f70375453e2b88b858b8e19225becb85028e04ec5be514d847609040598088a297150426184c92282022402b80b3037608ea8a4c4d50dd61c628a3c06f1f2545062a09140a28b00ec01e90b697cf2e7c5f38c05052e2e8a8a0c241228208fa8a1c297031d2f260338094970b2f2409c8b84970730140a38b82a27f15042ee84c30992171c11f823b17ea44fa8a0c4c3099242ca89fc2a303752e9e08880bf01bd2e7e89f8ba705222e7a89fc293052a2fa25cdd13f028a04ec5cd513f974e04dc5e4513ba2762e140a18ba6a277051489d513d80160114044513b828e2dea605c37d181544e608b8736a26f0b640a691358d121b2a899c0c101c544c679186aea25f173c2ed844d07a6112a896c52908cd44ae26184c903e206ea1c7c55706860e3a894c491224f1024231426784ce16ba891c4c3098e0d2a605c4c5098e10e41b04bf58056448a5dacbf5176a0a546055121a24218a2892c1eb0399448e06080691f25448626184c5223f017402d8514a23b1c147ec82d8a2370cc41a55119873a0f9a88bc193036d44560598086a2270a1c10682e6a22313ec52d84f4a21f382c634813d1a8d0d162b5834509c544362b98240a217046406e50fd8c1643f274fcc971ce2086474f5109816602ec1e44fe781723f9a1ffc56507fe02c41e5510781563dc22d0c5a70b4215221d1c5df074544162a3820d041e2ec2881c5830a0a16aa880c56320a916ce30882c48b6316cc29685b0a1ff17c473a50fd863a196a3a5c35f20e243dc22884fb1cee07b400b8f6e874711fc1d1874aa1f7102c22350f98356437a87bc35f0c32111a87ac4731ddd41f6308907c9e9f13147a750f38a0a137283ec63f20f91a9e0e682c28cff19fc3534fa19f421a52878c7230e59415e3089056a1df1ca438050ed8db21c4a78bc34f070a3c5a875c1f1037d3e361c2834e8b6b16d42db85e30dde3e3421750e984f61782873c1fb05ad43962b79054a1c7178c3234f13862e3c4a870c5d30541437e13e82a0a1bb1a3c0bd50db848608fc0d5820b0039436627f84d296b3052c5ac46b989da071c38f86b90575435686a811501ee39dc21b82bf21a1435e28981cb00c1435606480cb21a1434e05c818ca1a3188430f85e0881b005c00880ef0819433e0618f54a19b032c06485e0a197019c0548094a1870454861502d8a5a14ec1e443cfa05a14521e1c3cf0a660f1a1dbc3c3076e1522864c287041a0bb27aac11701bd16762d1859d0a913d362fd84e287d30dfc2798f551e99092e12583e8876b185c32e42c9876a0efc2a442c18592174c16050c79fae1cb2862c1970375136626c81baa187110407b50c18182037a85fcd39029238f285ec4db069542ee0348088a17301d409750b78bba173c16350b580d602d404450b383de06ea84cc39b21313bce0178ef2a16310242028afea15720cc3a14f7f8046009c0128d4a881b10342254e318bd23dfa12bc37904ad063e0c781a8889f183c31f827d0bea0bb42a085e085d741ac23682eb1c62120422749358c7e0a0c49a50a982321cda227d08f211a01cc79882752152180c85584a52162113c4f4898712222c3c84981f905fa069c3af86991e0d113e30190b301da113c81a86ef12961d7484950b393e2) (ReplayFast.packedGroup 6 0x48c91241af8ac217ec0d7520383fe0bdc040825905ae19c490152b7873a11da946c1ff256540e626290389f7306d47dc83c1047148c69468a988e73101439c512d8b0e469a293c2790c6a049c2939231225948a6254839d2452499295ac5670b594ace5dd82d6a01f0be45dd900e88d3127c234516d840e45b2958c6b1053149ee845812324f61d22957c313133d4ab602a826ca557071c3d351ed84ca47b281cc40b20710d4e1cb848106a6172423b51c185ee4702954c407080a2c7a953c211254b005c09652a3862e286a950c40b094a43dc78650378e9e1d2439c86fb206d4a7e183899e9f7b0fdc7de529ba19a03f223cc40b08fe4a6c23c529d8d9a0b7a615c709185613b294dc3970919146617d8518a25b44b416f50f78c320d7c87b9299a2a61142419c1ed03a111a618482790c6e101c093852708d214a429288330fa5149e1848279024e149a94bccf70a6a415294ac4a108c54a4e08b818ca4030fdc900409983260262948ccf3058d4a3e2a6825920d22ea45ec517980d245e2160c31b05811ace0d390690d660a6a946c8f51d1229aa898c27303f6069c16e9131053547d604083430ab21ca436b869902fe0ecc8ed84fd07da47d2945c1bd1627069c17e8d4682a30484589913502a14a262058934a50f01dc0964f1589423c5484946d18da20fc22fcc5f90c954a162b1864ca5073c8c385522f824e18dc82985270d8e48bc23452818d6e123277bc1651a1136260938ef70d963f6433687550fd6146c9044b538a7a08fa160cc2f05062d4c67b85c30c36444c17491fd0a6a0a8c6c48ba7058149fe2b3823ea4fb15f47d64b53a3320a0c7b182c3174e2d4a93dc6fb208d41fe0938f3520fd49e67918f7ca4ef02dc0f5826ca4eb185c18f8740a0ff0c3483f406d811647fc036847c835f0d1c0d7438187020f82939c1371af149c62428f66a4df0d7c30c858b222149b62518b1ea4d719b476640e9890203a20f4c1c71f5902660f481cc8107018c04c8082a4d3172422851a7a34e1ada933c12b02523e4a932c4a9031538a62538e28991315941fb8c88a4c73f7c8235261812a0f92723cd111bda0574723525f87ee49761ca83c8a4b70e041a74c538292314a92cc58909e90d1e017802d09c506be0d78346a4af13f48384c67880e319a916c7490df64894203874f0dca1d4436b922d2111495629f85e08a3309e42f3851886ef0ddc8c65253824a119a7c5c5e70c6210147c55251873a11ea28cc4050a31493e30684f4a49b114c20e524b88a64902924c1691a2914663048518a48f00f401f84faa48b06840cf43af87220eba921c1c70e193e2e2608f8a8187030c0714591868617ac25f83910aa21ca436b872302fe16441d5504d8bea4132920c0d1083948fe2ac84d2a47b1ba439a4b5396a60a7a91dc40b0bc148e629482daa46f049491252358d160532919cd5d243a3102918c6c708ce48be2928738a45b04f420f4f8b8c0a1ce2275c24d1f1613aa7a6c5890c2613da293c6370dfe1c1439c8fd90a4e0b7a26fc02d005208e21a3cf4d068e137a75cc015003204b21a3c385068d32261ca83ca87533ae41d48c889e8b15947a242b789820ada680cd0102ba375a8edc0810abe08928d9cd7b192a050c7214e3b99d236bc0ba8e449bbf05247214dad99de36dc0ba8e4e99cf339c8d98de699cf05840ae8d0e998b331471d8dad02ea339a662d1db1bbe0594662522b9a3235040ba8cb49bff04fc6ff501d841240721d1d10507460bb2914c5d108fd489e6b08e13027a31fa15bc1c7056d43be2f5834321de48962039220a447183c22552218722119a90fd15d011145368a68069048143be87784d6a43b02cc046521b8a5a14ec1e252198c1a13da90bcd0d1c8605746f241af835e00727cbc0151f2d48560aa8e34a427137c2708379066215ac1a35211816a4642907c4ff16e9483608a80f6a4173af46b784171d6d48262038466a40f036450a4f5f9ebe481673b8450a407154c11242efa20a0e8c17752018aca161c1ca875707c2019c88d83c8a3d317e483b908f23d247f28ffc069011547f613e91fd01820a8a8fec27d21be06e402d80df054547ee13291f98ace16ba870c5c321c147de13c8127081220cc7ff51f584aa16c28f9c5550bca13528f8c411074211da8f7c3971f2147b62b382090475477e8f490c890ff071c43f91dea3d707e45ec510d8c16196a7a8c567073a3d42859c573221a42cc11f51e98026005c0974f5387223d4a7d0c25903f23e8411251e781020bf463451498a9a13fc8a491dea3cb2f6434d8754a3bf13fc27651dd84e60bcc7e350e784e60bc487350d78a22435a1f4c1ed07d142662629098a07718fc81d513f8a5e44fa614c63f18510cd601f833497f718dc5fd4f1389463c4a8a5c52f22951036027840c8d73181c35c50f588d643d279fc4a11e7d319e2f58c6687c701741f14b5383d22d4a8e0c27923bd450e2c491dc912f00ec44b43bf877a0efa114c09f0451075e0eb914285d7123c175516d83e2470226cc1f109b1455e088916c831f075c0c751418a5e450284dc61b21351d36307874c8e77184439d47098c6e1c22072c11701c9019e0339156a3c7045c860511b86f2446a8f0c38322453ee62fd8fb8814714c40514d8d83263632679c02d19e5477e0fd830b05ad47763099110a3b7)))) (q (q (ReplayFast.packedGroup 6 0x183c83e8f1d0bc142162fa90f8838748e40e281c32651114601d803f08a13c767af803f06af0a1c78e8f5e83870d5c247849b11062214786812902563e4c9958a0106022c1c07180d90c1e070c5ac908500e60c5c87b921305c635c287bc07304e20c042f488851106172c79085f306a20d6c5aa801d0aaa08341aa87510e9e3f5c358927d05360704922508589363c345008301110a04ac44181291f26047c94485f316aa15541aa87530d12466418d873b029a421488b81671a91070e786840b21ee070c944532b881617d49965329838a48e41ab89358946126c595435786ae104659b849916c10d5e45688af1e1a04a4095835706060c04994893d142a0b8c307841086af2d847868129115e22b40958f93091e047c0c4893526564a84039840b1636179c9968a1504e203640a686870d161ac43aa829b17c61fac0d0893d0a960d5c1f182091dd608ea996c60f1ee94cae5b08f0d0312047c58d85f5142a0c042f180d9029a1a2c3aa87eb0aaa17cc5b6493588160c6c8cc8935265224f42f185f5264628543a98689029a036458d4f5f8ba63d7a994c303060224f46178a1485df0c6c49a926705dd4c9e27689cea4730714559849b153913de2f9850309ed10467c9863d0bea178420890f90039461623684aca03f0c448498f0b04013e96044808d0ace45727bdc0bf203d2ebe01f9184947b0bdc0408a3d175d1b1613c86c4975f0bdc7d243718eb63c243ae86b10ebe1a64394855903f609cc17885ed034e41a47bd82210532327c14d84d706e207945d74f3ba4723cea232c39108c94c962bf8842a09f413c1aa53238aba0c0c3f553218102325a806c309201932360a18c8ca63f16341f5531d86f60d8298dc2730bd24aca98cc0ed23514c5e7918710a4ab18f492a847ea3eb17fc3294fa785e604947d343b383fe47d21d6c3b30a360eb21d7c55b075d4c563a8872920d14c4e7ee81cca62315ec27681c70b2a0932987c6010946194a421c3070e22071c421824ca61b07c40dc50df8bea437a985cd2102ba32da984c283260f17d4150429d8bd20bf484580d90e9e1ac414e4a439486406a982cd0302ba3762761c4871d852fb60d38beca6071bec77a846508c614842dd8652a60317bc06c829aa13b038c899909ca5ff156c1aa525984fa3ca291dc0690039484e31e923a89ef184c2c49259242613da1dac31f07693d8e18f8f62a5fb1ff457752fb85f64aca97cc1271efa16fc23152ed8e5247ca8fdc2e5220901ae1cb856523f616bc1e4806b22294ba60fc812105ee47d2743c1f91d0d4b8e7b98f8680ff061c03f814e993f089c04f8220869b02041a68c9ea45b0d6c1f05225818204b2902c58103fe0c3c329875b1e12048416d50a388aa428a8fac30d05b53a1e84591f50ea1343674e8d0d048e3a1a900c1312176082411f42158a5208528fac30323e9426e1a18555211248b43f581410292489462c9054849f4b041af824f213603cc1cd4c9d81023272234c60908d1474e1f291a50d6d3efe2028fbea0ab101c1a1841e9f07159c7c185aea017474c9004fbf88aa1062790c5c90b8648142234bfb892a3efa5f5c40508aa2abe31b827901da182480546c581da1b12049c49f01252ab618680ea95570d748884aa38df63c8c5fd4a9b873a11fa548c39708fd1d2e2c5874a951316942a44733893a3c843994a7d80ba016c28a862a94df12a48ec4a1f8be62faa4e7ca7d11f22ab42f3863115364b8c3308665155e2aac93a8a1f14de2a24202845501da182421786ed0dc6107420c80d106720a9c55184bf05964b9c1378f59139d29be47c8aad153619945558661155e309c1829275143e182c72984a725da2a421d8c50d0b61085610a83b091f341544e78a6f0c9a29bc7b38aa314fa15bc2b888f8a0ab17e4537d073153629bc2428f31154641545558663155e41ee3059264a0ab17c453e856320aa41dc97489ce97d7182c5f54ecd9d9a1c0436b83910686155c83d8c66a5c7126424d92e31511412624a9048a5ef16341f052f580de1fea979c3e125e30df41b052ef80de04b293fc26524fd4bb624a818902464bbc382869102f603b497652ef88c61024976c7fd15114bae308862691f323e47448a6ea5d33a2447c52e784e217bc16552e5823601841be838704954b8e3fe8aaea5c307ac0cc8f6ea5bf03ec07a860f2199037608b80dc887f10fc12552dd811647fc10782ec98bf062462f52b1a0360bfc0d392b10e9d4b6e1c88722a5b33e3c88b84f69bbf050c6ef4f458c7a3d12206c047081940e631e9038a08b17ac822527d8bfe49f292fc56524bd05fe2f5817ea0d31564834467d8bd219f296bc5650b591bd633786f4a4b3184c92c52d5880e4b3a807c55d201d4b4e178893ea427363490952d18332074a89ac1ef065d256e309840f24b2123c4ad4f0784f20c240aa82de868f15a41a344e982423f1c89a84e88ce319c47834fc784f20c247e352cf8612149a388c2790e214b360ff82d686630cc41a452cb828a3492964c5811e4142d62b390b4a58f0bdc17988d6a16b099411c8f83047642d48fd5221824a48827dec5871f7928f651e86caa58b0bcc4a64d51838e3542115c22b04661522961c67104494b0630c835f08a14afe1918326a57b3da419752bb84ca0cba863c4c1218e13b295ccfd709d903e608880f88bf7) (q (ReplayFast.packedGroup 6 0x4445d180e48543199452940e58b9e171c31286270716039440284c314b215042ee852f098a19241978a6302361e6c15085148f3714dc2978bb50b5d0a860f8823b054223ac3cd89c097470444401c0e5100620142e785dd098613242e386250c4e2e840f9851104ca09ac03081b902320a845f389c09743173c26184c50b8e445c3124b8f977205a45c74b9f80561324263806f018200725c0c54f0aaa2db2421c127092a3ff23dec2790b5b07ec95941cf9e461512088c5ad10861ef407285dd0b8e073c5e081111ef60a8a088c111129d073e60280e50b9e131426485c705662fdc0e78b6f83da1892088c0e5098a132408881d317ed0446602828d01ca130c26482b317822dbc07a805b022206ec5cf4b6f851a30142e784c30992171c05f8b9f225606ec60c805f09ce30445b786288f7b1ef42d68b8517012e565c18a1705f627525c1c30105e62ad25c0c9b10602253a1fdc3fb156a4b4c50b47bd8b5a1ef42e3852f17022e0c17d82f70c9224fa5c1cf6512e12e062e385dd054215048a781b1170244fc17689b105f625c25c0d14f04ca26ae4d889af0cca267a421c4c5135616b626284c901ca074c2a085dd0a5e16b44218b8317ee0cbc1768b81047e2e4e05891b9216d2e062e785c723262e040a48ba1171b45a43134b83908616b40e384c501ca22942a085dd0a5e171c324832f05da2dd48838b8317fe091c5ca4b838bba13142e383010606284449c82a1036244fa421c5ad01ca173c2a085dd0a5e13142e38b8d114a071c42183250c920bb45ba8b8305661894313914722a609945e0830312712e0e6028bd5028a2e0c5fa8ba2971b131426480e503a615042ee8bf9064a2fdc1768bd3237a2e4c0ae8bbf028a3dec5d045ad8b5a131426480e503a6435c5fc80e50645210e26284c316d215042ee84c919ee3ddc5088939037a2fb22d6c2d501ca16b495f477d8bca44922d6c5c70a5e19242e786250c4e0e2c3be81ff05aa131426480e503a6177426182551df609945c682a1230e15fc0e388430b5a2f928c3c4c3098a2da449c8be91421451688089eca24b155497d50d7939e071c4b8495f92be0c244b84f658a82177426184c90b8e47f417648a5900a22940e387bc98272db48e18a14859f2c5c0e38a4081cb171c0728e75059d2fa6834928321cd2ede8b28086971b130c26491ca8b5b0fec7b28a1687f70fec17f82f913a9134e5db8b8d02ba2f1a167c0e5059e16b42e785dd09a60c9416145ad859e451407285370a5e16bc2d680b9248a044c86b4bb58172435a269c4c50992134a38dc1ed0399134e13481cc859f2ed407285dd0b8e0a84197871b04ca0b3c94488da859f1774197871b0a8241d42e38bb505424a242e38bb50bba0a843be80e50556130c50b8a0b0fbe27544a7855d0bca0be460c8be917ae30142d481df0216304c16780a50d7e461c974928309a52ed65da80e50b9e171c312802d228a173c29b84c30a5e13242e385110a264c3413385af00c21eec38d4bb5805a451407285c7216e2ed405c811b0c8e137285bc5cf0b8e189a5dac0e50b8e3fcc26e4b6f898a131c22083608f370bfc3cd477d89fa1df238dc4c50992449485b40e58b8e039427e84dc858b483c5b740e58986132493e828d251e03948a781bd0e350396947927d051a173c2ee84c301ca0b1416182a918e62ed2072c0e506362ad4947927d05e63062947d27d051a4914895928998e62f9a93ec77d2512177492285c724f94a26072852f0b8e4a225c2c52f17094a263248a169ecb2dbc0d3893e81cb4a3c944877d248a03942e784c3098a171c3138f6507161cec28a81f10a9e2a842ee85c7174e0a942f28be7155a253a947c66501c94a26261877d01ca153c7b28b110e76179c5548aad134949f65d382a2a48b491485b471b976a31cc39b90b700b61c6a922c1ed0e3548e626184c5240f016402b8514a39707bc0dc51c3834e24f2072c77d01ca451e26284c30b9e171c19791178c4e0e2c77d50f9818e451a7b2c5cf098613142e381ed1ec943de1c5851481cb130c2e785410bba13142e3907515661df487b80e5054206c47b2cf650a2903968958a15228203945f350f789fa130c5b684c9127a4c342ac904d142a17b45f3827305e20344359507d8b160d7c8e54e6f85260a547374fe5a40e2c6a7cec1f9251d3b967ce84bd09763b927cece4d096e392a78eca1701b22c7249ac5350a7a16b242ac3871fc9209e29691c2903f013c026802b005a014c3ee889b1e322152323c5110a260182255c8150956011401f80390096092c49a840123b2209c32386611045191e2558045009600e401f824b126a10042b185f1103e191a49ac03f007220243ab8935104d207e01c84ab007e092c022804b0802161c1f5839d090920461ce931e901316341ca83ea895712ac025804708b912ae404881f09562052404cf1d10323e4c404848f008e012c229845d101a129463388109f27161c01f8039072a3e72255c4ab0cc6209a78ec8151e3a3cc44114f1d8cc219944138a1f103d24d6331881e86af1624309924685df141492741c3838a48e40e182ef126a0d5a208c343191d0d5e20882ef9e3a2ddc45688af0816123c2f882ef0c1e22b4457840b0c7a123c786812902563e4c1ab85e09e3b102c31e8f0d025204ac24d848f110622145af8f930be2) (ReplayFast.packedGroup 6 0x213219ec2f7034e19c487342ef85ee0204014802f08221f2215bc081056e0bbc19e90ff0fa90cf6014802d17a50bbe1a3802b005221243e880d905fa310215bd1010dba207213bd0ff0f5d06be33187a5035e163c44341af84ee2f9c0d742778b1e0134028905d04d906be33181af09be198c3bd41af868e00ac016825910f61f340d38d4501b221120d1c7c7009a00a401680530f9a10041f78c7b043a3962021c7d504b21daa020c297052a321200fc65f003e2134020855b074a007c32081a30086212440381cb0dba17943f3856710161ef43bb40d785fe156c25f80d6834701042ad801f0c8218cc017879d0f92160415381cb1092159c25f877703f20bfc06bc1a703463c0480d87510d32035c39141a38e0e1d3c80d40d7874e089a021c043000a000c00481ae80cb160c1774041803e190442681cb0aca20a200fc2b7003e010432081cb0ace159401782a70bce201c3c987f10fca3a1c3b640418cc2007c01782a7009e013402880531fd619040e585670939007e39387491e461d3c35887510d321ca43d78581056e1fe43b285e70c66007c0038051100e1f5439e881d23321e1c2ae81f905fe138425f81a720d23c045ec8723044e327c0f28341067a019439d81cd09ca140439086cf0082035c14d81a304ee0002270c2b70ff2201c3ea8bef0e4e1d2479187af056e1fe439e881d23321e1c6028893000e00b401780510e7607342f9850309c11cf618790648e4f0adc3fc85e7100e1f54393855b20361fac3c382f523322072393c2b70ff2201c3ea8bef0aaa1c9c84587868e4f1ebc8cc881d03fe0c3c33ec2f526350ade33e87af0b020c5415b8603005600b439e87491dea3c8c32981c320ca1c9a39ec67d005600b484587871732224c2aa83550e4f0a7c3ea467d8cc21e9418a867d102609e40ff85e70c82072c2a5856725661c0e015802d053e3fb233ec029005a1cf436e8661005e0a9c43d849d8c82072c2b28661105a193c1a18703172e1c9a15bcbe70c82013c026802f00a2014c15b88710f960a9c0e5886b0aca159c4158c050ef10ade5f386030c820adc13887910faa072c2b28f150f8d0ade2038be70c06179c3208633005e0adc3c887d50b020a9c0e587d10a9615942b384bf0f8e1dac1c881f921e10ade20386030bce18cc24e901b056e1e1c5cc8893097e155433e42b7a036101c028800705563dbc30185e70c8218cc015802f054e072c2a585650ace1fac3ba87670f061e041a18315038e0adc1498d54893b014400382ab1ede180c319874f206e40645ea849d111e001c42f926f1139223e01782a70bb2223a603c27117a930161a18b9697ff03643ea4bef912620d42f98bee97f300ac01687c71e321dd25fbc5f50c492fa60fd8be90b2a2f625f7c02d005e15ac2714b99805a00bc5cc47bd86160be43de4b97a0362e5c7804bed8abe3f12443c8870cbe19844414887910e198c4544be7805600b414f4be5838217625edc02f112a0a9c45447838f0e17643c14bd5897e3fda5e9c1a723cd1bce20486f320012f3610d8e5e97873f3429492f89783156c7a94bbf82e205a46dc4bb999e205b465f4bb59c560a5c71b4bb39c0633ac6d84bada23a118a5d1c1211479207e1a38051103d2e7e17e812522612e662f98fb69727310469b81391a592e3e0858d6c8b5b15742d6438f8bd60e3a2fbc08105fa036491943798c3a17d413d9212868f17dc1a3433186f20cc25c5c24704b5165e2cb83751e552e1e85485f522c52e161168a4a9653181c8634a91891a2a4424345d587121752047cbcf026e2eca03cc08f00f1216632f8a50900b044c0c645d5898613142d48efa8857101420f44258b1e1452047d1e1011d06960899080818b00ec0638b8a811f448c1c28c0680fb017406f407988562eb40d28bdb022e01f404780c508da2f340c680b1015601e45cc816917850ef6058818c818b10ac5d681a517b6023c29f80c4834b10ac5d68ba7034907561de848c834b2f0c2158bad02aa05745e681a51731023e5c28487184101f66108c2508562eb403e81d522d2023a0eac5dd0b8e173c2ed925500fa30942158bad174612d45ed408f8962307a03ec805171e10ac5d685cf0bb617742e3807d24aa06945cc808f00b643020d2c039173d023e0478c2508562eb401585370a7e0fac1bd81a5225e225c0b28bda834b1314263931c80fb2e3c60f8805184a10ac5d685cf0bb6130c2648ba7090e2e4c5e185d50896453c5c38033084a040c22b88591652245c37c807d0cf207540d281b917dd2e3e2158bad0b9e176c2ee85c722d249545c78bdb174744e424390e509092e3e2158bad22d22f340aa8b8e97270ef4242480588562eb44028bdb1726478c5e64b9388562eb42e785db0bba171c08f9255172501e608b802b007602fc03c80ab03192e4e29f852f1eaa121c2428011229e0f247f38086971f2e9c5e14805984a20140ad8bcc900b10ac5d6802b02c205945e18b99007643e2215c42b100a2e4c5c34b8b8992131c014923a9007016c0dc45d586c6173c2ee85d5098a171c60f8369225e200a215cbdb028a303a212c423098a131c212842b183e4bc460e48058292303a401c3351839063e10e818e8f372e3c0aa815717150396072879b10060c2418989709007039418285410bba0b9a3cdc80301ca0446182832681cb))) (q (q (ReplayFast.packedGroup 6 0x48ba367c5f523f91ace2a98fa08d5b01dc7a4415185ee0542338c5e71b1115de2bb887e8c3318643a544e985ee13a22c8c6350b21196e001838b03e63fd2311c231237d16de17e89cc8a8b0bec7e345078bde3d72280c039007e092c27085070a0212b41ce83e50b0e151444286610c9a22aa1d9c121076515162838501007e00e412584ad073a0f942c584e10b6e15143d388810c46196632f88888c47217438e875f0e52188c7b3887c8c4713fc86c8339078a20bc0bf88468b6f00fc01c84e10a8a438c44485e7108d151633185068a03151478785008abf055c66745458abe3c3c2838039007e092c2478869105e151444285870b6e22041c887a706323d6c3d64545807200fc270865f0a8916de30c92468abf00fc01c839507ca162c7c98f0f0a0e092c247855f0b6e21cc3d88b59109e0c643d6875b1f3e41222dbc6630abf21a43d38881108e0c6420387ad0eb63e7c7c245458c9a2222283c5070b0e22bc4468527007200fc270864c8a4f19944594507807200fc1f2839d111a14060238045007200ec0c686c303121c92270c52d0a660f920ecc1d90d5a2e2a26fc5c30b92113224ec03f0076102c8d8446b800608348d5437f9f7a1adc1fb8565072a161c26384c500f20dfc19c83e524be44245e4442980063ef435b81f307ee161c1ca875707c2469c0568f430b8e176c2e7845b0f76112a210c119074e106e307845c854b17d41524415887a3fc21b3c367194a0da4650436786ce0dcc65144118aca176426280a317fa440c97083950b410ff6034846d025d0e9e08c8b86868f000c93392128443154c0fc825904410b3e58881a70bda156413981fb05e20b3c83486b30e161c54791869b05ba04f411342cf859e2c4458e901b06830bc40fd8273034e17b42ac87510e9e1d2434c86b11e46089c14d813d05b90b3e27e82f103f609cc31b8b11034e15642f884dd14820d042fe860f0c1a2bd458b898b0e220c1c167857f0d921b1c8d48fd717aa10a47d643418a8a4c5c4c542ef8136027c61b42b78206040475e42a38be213f427f86230c1a23e211ec4210b6e106a0e7c239047e06540dd41cb800601840f98624835f000c61c86248347158428691c4832f179c782920881af17d414f82a303de065c0dc405383f64b0c3884051a28a2c6a026c5650b060ff428385aa80072f9c001402f81da04846ce40298bd200a2016c2f520ca09dc3648595257100a617a928c803f151c1e4400584b247aa001c01f000a00a445680031162199444540298052000c3da80510cca1e92014c051009a09540178003005200b412c805304721e22029c58d21fa182c8868305063e07f4932848f0cca1fb4409886704e24042028c58d20be182c2c6865b000a220c3058003115200bc18f831d0ff22074803926505ea210c438404d805e0014026804f060a01443d7831f063a1fe440e900705ea09dc44e86131106210c932887080a3013c182802f009a17a42c6860b00a219943fe865924ca216c247886708120c7c18e87ed102609c4304922e80a3182c182831f063a1ff493287930f2e1e7c3d086090812149a027c60b20b101362c6910d00061ed40178305063e0c743ff882104e2182c0fe81ff24ca1ff4247887510c210243e9860901da48bc2da86c6805f00143ea80030fae19943e64007a1ce069c0e740058006007c014802d005e1cfc15381cb0a5a00143ee87d70ed61f4493a90fd0bca1efc80787c2800b000c0e585650a5a00bc1538029005a1cfc00f8007000a0134458878921fa0bc4410404d803e1c0c17f877121fa1e32003c029005a1cfc00f92750f1a22645e9883c800b000c0e58565005e0a9c014802d0e7e001c0288f6f0bb200143ff87930eda1fc43f287f50c6207e42bf80d6800b01440038f6f0bb200bc1538029005a1cfc00180050f6a1e2444a8d43113d00161388051000e3dbc2ec8003039614b401782a7005200b439f858f003e18c4002878d0ece1e0c3c090fd038e08f472884d11d05001602880071ede000c0e5852d005e0a9c00f804f009a00a40168053000a226c44787a921fa071c40b8c711ca2086413b4005805a01440038f6f034e013c00280f51811010e17f8009834e3022001d0ff00122f9c3c8804d00a21f542f8905d0c9209b43b580430ade068c0014009851a06bc31c8005000e00242f8860b0c92192c296852f0cb619643f0831f0516189c2f0843b08d61052015c617063e196a001c003005200ac620802d1a8e013402880530be243fc32485710ade09b42008d5d1aee08642cc87868007013c026818d035e1f8400280030c1617c4324852d0cb61964325852f0c72001c18f828b0bc211ac09a802917e109de0ff9324835f2f9c00f881f20ba1e3200fc01f04ee06bc5ed8277003e0adc41b885105de1e241a18837005200bc2468c9c85df09dc00f802d035e22a4014873e856f007c13b81af115200a4017925e84ef06bc13b90ff20ba1e1a13bc347005200bc13b82b71126497c41842b784ee00a401782b7109a497c41442b784ee00ac01682b7106a43943ea8bff16250ade1098029005e440492f8bf884ef157c13b81f9042616041a386390c6600ac0148003000e020415b82d5061e084417788931092158c88087d121ce03643648b7b16f21c8c1c6839e85df0bdc0408029005e0cf417791010822) (ReplayFast.packedGroup 6 0x364240828d01ca18e42f8824d0ba60a1c78b80c3037a35cc6a582911ad509363f0892b00a2039431c85f10c9214d483a82ed11d611bc2f085fd0c1e247424c90ae80a31f8416a8735074a3cc4028824d0aa209f488085f9211e47540e18b6d05d61b3c49e92dd0686006c1a64551849a1f8487f8a14849b1f841268a05049a014479887e101ca17e484782c121be11bc52981a116ae267c39085eb229218345ae424da0ba1cd402883ef1e621f8412688db141602041a185eb075a1b5438386e50fae3efc508859713e5093639a80511e621f8407285f504fa17e494b908f0582437c182846f03421c8412688eb126623141a185eb208a452438989390dd240e47df891c849b0fbc040824d134a0d0c82290ed075909362a8857b03f2096411186970d2a1c1c34e9045049a29640e3860d16d1014679887e101ca27b40288b110bf24a5c84791d513160c1418d846f122a290439081f904b215dc3068b168e6b1f8407280e913be17d488082c112fe2bac51b831320ee17e48478f31121611bc57081f904b21c842bb860d15cd0d4e265848f06a6084c78f808b0fc20a3417e81a70e6a06f48f38841074604a40718f11157d1cd60d385ed091e0d4c1098f1f01161f8416a820d20ea19744bf8a3709322b2c9508ae7229243fc0e1465d834e0bf414684cb042602048f381bf1fa6317a328c05d1f950e1646882f9139106b610381ac86670e14199834a8c9b4134983827f1edd16f68ae91888b57040c1b4842708ad165e20584a500064a82291c4c30be6178228fc04d09263e52230c04d092649aa216c56d238907960f2859686bf046432e435d861e42421a4c603009a19b42498633080e118429085250ca64b9c3ad404d89261d84331866106920134329858106ba26b2026c4930ec2198c330834905be193c5ac804d0d961c4c2de86030c0246742c584c514be2cd44d685ab20e241f477c84fd16d605fc5749053072a2ac47c8893b19e641a49848a1286bb01348ce4349809a0d7c291864d0926147c4b7834900ca0d4428286631f7a111c4be860108121fdc76e86ff07a61bbc76d84b708590d262ec850500ca124c22f864f063636340d189a3177a0d741ac8fbd095a0d24436464d8fea148e28f835f009a124c3b082df0b02194c30186010a4629744e791cf0e76466418d8b67126e33cc7399309034e283a291c0650a0a17645de8a8d148a466418d8fbd239e33cc76f8e7306622ccc2688ed88a3f0d7c249876105be193428f85810ca6180c3008a5d177a291228fc64d06be1d84249851f0ca6180c4ae451f8a3e148c282860d0c9a0d7c33186330ca2111c4ae840904f21cd42f186248a4719341af84930ec20b7c3658a5d0c06194c291861a8c9b1d8436584930c9a0d7c24987f50a0a3ef44be91cf13463b344c447f586be124c3b082df135119362c086530b7a414230dc2790fa50d7e2b1864d009b41b4026424f93e2252c300909083db17c477e86270cb60ca2026c1ed0cc6117c1af824f0c1a19842d585830a0a491c2418af3009a4b5c3cf845b233516ae3308b18849f07b424987610cc60b7c22f86010ca61604330824e888f26b45de8990849f093c58c435f8cc207b4249876105be2c52127c4830b5626a20f6c123049e117c0f686610cc6111c1af84830b562ac21afc447049e43fc1af44478ec2412c87f8f310cc6124c77185350ade41d422386030ca616044d08ecd12f5111e5198ecd14ad0d7e798866309263b8c552856f1d9a29c20f6c76109260b7c22f864f0cc607b216fc57d23e9093e24993030dc21b2c327824f0a4616042bc857d05be16e413782730cc20d7c5ac90ff13510d7e203845f088e120c1af85ab8a0a3ef21afc35f1425111e20384931e6243fc771856f06be281c76689da86bf40ac9258f58849f124c3b086cb08be194c2de82df03f6121c87f8f310cc6124c77185710ade24bc766890683db2d6487f8486822b158c2d540f387121002001d07120fa07b40e4835f0c36162c923824f088e4b0407981150736000c1f547f18c6a4b6a3f6c31d184d1f9e18e902121f91f9630586268fbb01a409647d78bd643623eac0b304d91f462518f2e8f9b0bec1d947cb804a009c2f684d68007000c42a46478006191a3e4c003175d1f1e00191fa849f000c12747c380064b921d1c00307451efe00188968f7b000c8d747b5800644123d8c00318711ebe00190f48f5b000c84c47a9800640ea3d2c00318511e860018eea8827000c209479f80063f8a3cec0031ddd0e6e001839a8f2f000c7cd479380062ec23c8c0031e850076001801c80c3000c03047338b021cca3c6c5f5064a478c7ac919f053e174c13f82812046189408d81f10a22143498685670f1a4594096478d800601140588eb921b51e2610d821718d50b2e25f85ed04e20b2a3c3c5db0ba2175c2e4929a8f074544324478180060e1c7ed477b8602290a362c3090d8901ae29e806a8ef317ac84d477789322faa359c57b0d651dd679891e88ee30c4c81f476d8bda2e7a19ec1fb067900a613980288bbf177c7af42158a3a0852399c6010e651dae2f492b08ecf179c96a47658bce2ab2235c07508d51d5e2eb83a68e9717ac82a473f893e400239ec55721dd185e30b8f628e4f12a440847218bea3dd226cc5f509b11c7608c862a8e0718dc8fb46dd861a)) (q (ReplayFast.packedGroup 6 0x18e42da870d1eb2017c815862b261a07c428a801700f91c362e9827f261a3bf202fc5b51e5a0e9c08c80170c1e06e402f845c8b6b438414f83a7204515de9188a7883db325c6be81431c89044608883051e6243fc19480b71f6206347e98047023607b4315860d0a2915a634e82fd140d154e17b869c8a07016402f826c89c739ac10c8c9089730864649448193da24541678a828693126c24c8495164d0d1e18b831912810a8e1518aa1253e294a151d2a3061e0c2c4ab422186260c3418c8a24831725c418b895081cb062c3ad87ff03161d74372875f044216fc2dc82710546039450c905708a63c0c53240e58e5243fc2f8906f0c923cc451989530a5a28bc24080e514610a8e82e88ed20de237a110d0ff20ba0884482880b120d08860c5875f0e5217c411084dd20de13f48348f3114d908860c582a3068e088456b86dd139d08860c582a3068e1d7c39480e504420144798866315a908860c5875f05460d1c7b98a6b1432490c3318220868f1d747fc90ff14e22b8c8378a33068e183c563877112f50d1e798834715bd0a8e0c5875f0e5243fc3068ef906920a8c56f434986922b5436e8a6c869318340c583478ebe1ca4151d06909fa3bf2110c05112c1062e14690ff20ba16d41a38051069215a4306858b09c6088453a8a7114da062c93287fd1fba12fc2f6848f14d2299c18f863508121dd450c86090de61cb42298729054641a2110d05d051a162c271860d21fe17c48738f230a062b7c5708fdd063e062c24787fd24ca439c365868f0cda1b1c3778f230be2154c79b870d159e25e456280ed0e7e15ec1108127097205ea2b4c3470b6a15dc13985688aef014487f8a7514e2273c305858d24ca2584886825903f20c7c9388a190aee29b22b4c3470b6a43fc2f890e71e4615a45738ae30c1649942a98f3724e22b722b4c5b521ce1b1c7fc834721fe15a4575858d0ffa25ec8868ac7063e1dc451945698b6a439c365866d0d8e3fe47918349068e154c2b4858d1026443418f870c8ad3154c87386c70dca205c565860f0ad1205e2838abe8ad3439c36386b10dca3c8c17885f11e6e2b842b4862708a62afc06c930120f208f2409c5f10c1649943fe8f3724e22b143b889788e1b28dc305818b24ca1ff42478a2b1452049c8934349868e01442da90ff20ba2b645358adb0aa60bc4873858d1e4625dc886881304b20c7c56b827714590d1e2da90ff068e0bc487386c90d8e1a6437286b106922b642bc8be915aa1c34307930f15851c362b482730be21c3455b4813851a17c4306858b1e6e138c56a45038ab23cda271c60d0a050d2687f866321ce1b1c35886e515760bc413985f101b24c0428381a1034e2b1c56f860f0ad2138a1a3c5b5051a43fc82e85f1068e0d24409864b0c923cc429a909d0cc62b7c0e18abb05fa03641a68b13050e06f2409c66314e10d261a390ff0cc62b4453885f10c9214d483a8a3306922aea408c4850c950d1e2da90ff0be22b6453585790c9214d483a8a2d0c06194c1a384a115990d1e247882f051a17c41d19133156e0bf406c84a31ae22b0c171860f068d1c3606c93010342138e31384e308a60ce411e45038a064b62110c55321ce1b243878fd71ee61a640fd82f104b21c3411080050b3607040d084fd1e9a3e3c56e9311145d16d687f905d120a241c2da880b91da1b7633180508b6b09cc179905d21fe241c331890b0c16062c2c692650ffa22ec247910d12062404966831f08121b1c46f80ed0c1216d436e480789360b7c3ad87ff9e1247723fcc1250a3d1fd66d3815d19c1054604081508fc328740e3896a8eeb286413889c28edb03643b6442988520dfc89647619cd23aa414a8d708e6b11c409746fd991a35c2359c27f03711a7634e89330d6624bc33189248d671a7449990ff12621984492469d91821bf449686130d3a499448f469d8ffa117c0fe86b30d3a23da37ed05b11ca0c4c0fe81c70ffa2464254891f0d6623dc0ff82790fa63fa480646cf89420bec09286fc8d670c743278051126224943328c27125d1a7648c891f08122304492849903fe2f84472831f22e5039627f906880a31f84072869d00a241cc4ef405180a20e94242919c8d3b01443ba4695a26a06e20f4c57f03d1039679880e48cbb082478d45f99afa0a5473845519a72051c62140e58aa2417402887e101ca248c58085f11dda3a2456941ed83da0c9a072c5f90fc2417487f80e48bf315442f886490a6a3bb482e80510fc20a3484e91df037a3c64203890b07220364091874b18b2119a240c60d0e523dcc8348481202515462f886490a6a3bb482e90ff051a01443f08b4912662db4570863507222c4484e82fd01b202045d286b3134912065b781c11ede1c34182911280a301448ce40e5922a15444c5405180a21f8424080e5157e2c2c7988b1120ba24544c585511cea172c96e865c8aa32c6c17e8b111f3a13f427f8b1706a717c4126c60d0c49039624087e101ca09347988ae0849b014406c80e509020a343f08f3116ae43fc82e85f10c922db4499853507de020417e909d1882471c6bb40e589961204028828d0fc2039431c80d9049a2b6c82e890b06a615442e585d3050e030c945455192160bf40d384cb051a06241a6820d037a2c4c89c8e2c869b4274176846d1af9093682e834300a23a2426587e100a2) (ReplayFast.packedGroup 6 0xe3e204849f08c50e06084810d021e34d21a9c5390a860f921a7c53f0a6e0f921a4c3c121750cf608d845c8663055c5df42df80b64ab216bccd71bfa05746ce42cf834e2f645d49044851f4774785930e8517238c076891681cf039c392815502ba337a127c04f095908960908123151d088e1a4870d165e127c5a0419d988e322c14a8c6e82a332bc713813d1b2d04460908189147903960ce821100220a2a045c495024e498c7be405f8312412409192350e09014e1388b28800f43fc82e85f10c9214b402f84d5000e014c46988d7011638a433188da8117001c3c4905d1e621a7402f8053119a0d0c2f590ff11ae234c46780e508aa10147df88c7071e1b8430484fd09fe1b7c46a866312b6236a029c08b00a6135400390ff20ba2444331907b122903962f890ff20ba415c26e8f25215a0cbc0f9826c8117014c82e8f31000e1a742f685f10f12017c324852f1dda43fc31c834301b2044407285bf04e2107c3738729208a05fc14784fd0116137430588eb0cc6239a088c4d5000e4174319863700a20442072c0e501b2001c3c4905d1e621a741a180530bda12fc87f81510cc6246c300842a82a3039406c85f109aa001c3c4905d1e621a741a185ed097e017c324852f1dda18e4028811105e6022c2fe860b08562472088d07b11fd039606c85f10c961354003878920ba3cc434e834300a6017c324852f0a5a3bb487f86390c1e38a478b80c31ae60bcc072866300a223fa072c8fb03860bac6c54053a0ba3cc4003869d0bda12fc2f884d50f12017c08886490a6a14bc7768639121a0d0c06c80e50aee0144837909d0c66238c138860300a63c5c6bf842b122e484c1718f0c81cb243406c869d0bda12fc31b827305e6014c045cf17018635ca029c5fd0c1e10ac48b40078be204447988eed20ba014c045815101ca001c19e8576800f014c0a881a7022217c477680e5011619242a58f3121fe088c11290e7000e1b243058729208a0b3a112c11100a605442f88eed01ca3a2487f811109aa014c04581510be23bb4072822320f62a0a111c33d1d1220420a8c5f100be3bb487f815113ae276c111866313bd088e83d84d482a3054404580530be2135402f86491dda4174111822520f62812112c5f120ba3bb402f84d500a6022c0a880810c920444111824f05ee152c29683ef044a0d0c4f6910d063e13a44da422583f60eb436a86d30db61c1c791869b05ae08942dc8595247d093e83d89d48447088c33189ca84470204299852d1e620bdc12782230686198c4f1424f8af2123c252866313de180479342238446323c84a91c72231088e1988381069d054604580530be2135402f81111e6243fc82e89d106a627a4963866b0446304c24d81508447017c87f85f100a60d4c04589d10c9214b4886831f09d201ca0a8c64f02a20b7c127859716b105463af875b0e523c240bf91c109fa13744de408b80a617c432584d500be044432485351e623bb487f905d05aa0144837909d044605440e183530aa6252c4de89e90b02020430185eb0686194c3af875d0e521b948228fbf034227c4252808a8aa70b540e1881f23fe11b4405435394023a24583415182a2088c029805f04b21b744a38e891305088e02885f100be044440b415180a217c402f81111dda43fc409805100a617c432584d500be0444324854b0a6a3cc477690ff20ba0d4c0a8909d0446198c4f4422381020b5411181a10cc6070c175808b9e3e022c62386fd0b6a325c0a2832518c90d4e837805100a612fc2f8864b09aa017c08886490a6a14cc2968f311dda43fc82e81511372278c50086030bd60d0c2a986d50e0e05fc3eb84fd06a627fa2a9c57901021f3c31983ad07da154c247846d094a194c17689ef0eba09bc39c455387460f8488c91ff066246f463c42238102411438987150db21a6c5f68529044505460d382fd0102207c8ff8c771dfe479a029c5f100be044432485351e623bb487f905d00a6014484e81510ad203942a985f71605154e029805120ba43fc2f8864b1e62017c26a86490a6a42742b486630aa515a64fe8663140d054602f8f3121fe05445038259129105462f886490c961354029853500be42740288f3121fe41742a98f3102a1154e16a8569161e070c06c815385d635f20a8c2590cc62662029c5f100be04447988eed21fe41740298a07154a15a456f8b0f03f6439c04080d90d921b2c34c868923b630540a940538be2017c0888f311dda014c2a980e50cc605422a9c66313f9054654c8b0301b20542029c5f100be19242a5852d1e623bb482e85b713b2273450585530102443418f89491376096402945b789aa3cc441481110be23bb4072805f0c9214bc798905d0c72096441585b714f62aa404080d90c16030c919482b822217c477680e504e6480a414d07b1349207e86482ed037a174c40f90a90c4d10ae202923d085520868208f2e903f0bf40d38b131c16443c09b90a11c592076875862a902f3bb487f881381ca275c33189da9023198c53f480b85fa4c823c4c05f022217c4776905d01ca232a271c78909c51ffe0a481471a8102be0578f708eeb17ac2f78a0a8e1b128493646fd9d3e1bf410b821d19011bf65e68c6e8b6b32646c245518aa242fc63045518dfa05142a844d58be23bb4408407d8bd6135202fc5f10c9214bc79890ff20ba))))) (q (q (q (ReplayFast.packedGroup 6 0x233e4588651043a0cba466d01500e5232e18b8072918317d4874421d8f6218aa10bc21718fa087472d42178436085c63648bb8bce17942f489e4916322a477248af9706285a456c273203d22ae8ca90228eaf15743ab48a99fe618aa44fc30311912276188831912dd226e962896e9133452c0349140912f44cc8ff87d6912b36dc72484271c99223e13d904d0c224a4225ac88f096212d47264207840e0072449c63d1f69223e77484bb1c9d222e727814710be4644657439f8ace0e7a21fc58707ee474a122c43f048a092466a443f99b6091c7064435887e10d2444c58523f1221e6fc92491c4d057e443815f02ba3442443cded02c6333a442c58707d50e1e1c583870b61220e01c803f049521fe68a81571c4d21f6299853b0b5d21ee2f489e290e7419c58d48379e160d723fac5ad25661d5e2aa869c8e1b004c952468b84e60534342868b1e461d54827469b910a22bc33088aa878300e441b43159b5a21cc6fc815d1a29062e1848315031505ae34d816a86630cc41e087f502c21c3232cc479090d186605891b8860f031c84b402d860e00b228fcce71c75000e0018618820b041432c4331823e0cc2141c2830a3d143e08b83bc83b317443ab41b38a1e06ca01ac03503b1079624a8bc2814f029c0f2416b99fe330c0b58cd690b3198c32f8b0885430a84331885885430a84531487586320c440c5487382c20594667487182b6059466f486d90d2267432f899e90d3198c434486b8b8649a2434c665136110d612584350a7e14dc1f3486785620abc6e74861872a463a293c92b04b2267a152c2a50a4e2232263c4c7098a14fc29b92f290bf3b5c713813b1c9d20c642f88311a7e04ec698483190be0514418485f9af6390c09b8e1c90b7305c09d8bce90ab1f743eb485185c60c8a426c1ef108921268df87d6885b35ec6b782911a9906ce0d9842c908b1acc0df483d80260664412482d8242048c54a48298182425a3c4ca9f05e6280a2c9d1bd083d023604681fc878f20a43c443998b261664750408d811a163425490fd02610d3e05080a7013a30d2161c287003908b623687d6811b02341c383d924520cf48ad8007090e039a046d0ad011a0e541cc8f25231618ec2c782c3174209b42b9822d069e0ca2161d0ad0732432c8c582c305ad0e66856860b0c76163c1cc8ba1074e107a1ccc007011a12a4792882d090e16341ca838b078e0e64930482d890e157a414c82d1ab60a446a2479b81da1ae2269c79b09a51c9609e813f192919ae2b9823e8587182c3608ff1002e032418f82c28c930bc449b44d599fa383c0b48dd2811b213c046434f8cae1522046c58d0c16163c7928851215a18ec09c80a9011202341a78011074e457490684d5046a1c922fbcde31a1605a470c44fb8b3213ea09cc1391052390a0e5c0b3039515de33585950aed0b0e98982c28ad319242ca85688abf212442242d785ae21342af883d0bed21262cc884890a30e1c200484f800e1232426c59905ad21262c98ea6908b3a8c2ca8ee6907b055c0aa85991999157e2cc855e85af0b5c41e815702aa330a41ecce502d236aa41bc0ad03951c962cc8dd7242a384a2afcdb319da05a470244d59c46363c09b8e4a81cf1354073855f0e49142e2858060906b363c653813d1c4505ce6db817319dd20ae41a8e3489f731fc74e81411c25007e29a801e878747841e24399878600541cc8fae827313ec64a81391c3913ee09d882a833713ec8a1819b1e810f16297853f07890f36297853f07991ace7ac86b3053d20d60a38c7e906304fc70340f9817e03e2416c789052e0a4c72a4037806600da26ac0e71b4910ae2378486883f135420f842b18a634a2415c14718b520a663181411c0d207e5be8bde869f302c1a7481782163daa154d063218a0aa41634813845a08d42a448119aee04dc70c480b8a664012296c52d16a51f5e40587d71a7d202e8d98147028a31123ebcddf18c51f3e1cd83e48f13395c74a82951ab908de6ec8ea9056a39e2117c237045d1b7e7358ed109a23b1a2f5c6df1a6634d41488d36826b004c09a4037806e17aa3a2c36125ed00860118025004230f239cc43909f51c5638a8eb11bd20acc74547158e2a376c1578dca8e2b0ac415a8e7c87df0ac415a8e7e82b30fbc0ac4211842204d600b81348e0700cc381470d82ca32f20accbb302b2334c0b98d9889cf139c52a4703806a00c466046e78dba36f414b8dd88dbf2ed414982951c591b7614982951b7d1b6e2bd92e28db300c466746d588124b3a34dc69b1c2205cc6ce469b82de05a46ea427f9b1a09fc95e45fd8d3617f232cc381171d0a96331865884ff09fc152469b8d36055c0aa8cb08d3734640b48cb487df05641f7816302be32f2335cc830b2631ea19ac33507c9192e3088bf68c9335942c98d5e8c67182438145fd996634a40ae8d168bef33740ae8da28bd700c466545df82ca057469345b7888a03f22bbc599195115a62cc8d908aa718ec31e84ac83bf077c74b81dd1cc9077e0ef81e31cb914e614982971cc5147e14485de89d3101c28f44d5883e051c3a2446399d238040b48dae885704fc0a08c3a883f2fc45c943ef9b42380c0ae8cda82b30fbc0b7815902d632fa1f7cbb302ae0554664433187820cc40aa815b19a10f061e0833117710f066698d9902ea38221d6c5ef210d) (q (ReplayFast.packedGroup 6 0x33a247acd9f02ba336207bc11301ed239e0f181dd1cc123960c4846291bf0c9420f48dba4be0e5412b843e91b3187416348d7a236497246ac23922da08fa353c12302422a4a07dc01101c503de07b80fb002e032435348cd91623dba2cac52d10160f921dfc8cd077d0e661cc8ed10b2a3a62215c60f085522b645881cc8277385c6b4813f1d5104de09d81368d3708245254237915a08dc6f082b31d010a96152869a90cf35dc64881431c7d113630791a30899212e29a884a904f161c41385ae885710ac22540b38166219a466c8cd0282052469548cd987e04fc62b48ad846e0ac41578dc6912f18e4059921d229e3e92433c3b7243d1c6e279871a87df0fbc4338ddc90f3365c0a48cae8b7b02d42de483d8c1e226a15acd1f1a9e0ad46b4413b827605146ff4101820e0402408ca5b1b1a20f2080c1011a410cd629f83348b87170c2e4844a8e57325444b8e1c87034b2c6f2410b915a2042082c1050702042a36fc6df1c81009601180251a8d0bf639582fd10f11bde4668dae821738e4083810b1a79115e1b4836f1dc10fc61b983f10dee115a013c023004e362a468c45b08b20182285c0330062331a284c5090a1520464088e3e8dbf49cc70d44e78dbe3b2474284e71da1233e2f58145028e30fc1488c3c919b34840a18c4a827734ac09d8d348a7314e46a482911ad104f670c8d77027a3242458c1931079226644c8eaa915b22b409d81451a5d22b6702813f1a7504de70a8d67026e38da44fccb7026e336244dc73701c642a4206445786e6115a01ac09b006922666bc82951cd90ede0598b85076d225e09e8d7a912b357463b813d1c1d073e2b981ce9117045c8b04227834e1564113487b827a364a43cc2fb113d217e0a48ed490ab226c18082fb12851cae17e872b13a50bf617e82f3060223f241bc66114251d0e3a183030602236a415c79f064d200e01c803f11091ffe3048c068f132d1477c8b4a8e87285c17e893e8bdf12fc2f7472b85e60bdc46c43598b160d64284924e8df31e8419746d184f23ffc7f482ba8bdf18dc13985ef215519463089083074e418a317c2f3061d18a617d89c88bf3147478245ab8a1a18aa29dc5871cea453c10890b5032a224a299c5e710f5023e0478bde89c72e6c5eb430f861e20dc3a144c98cbe2a7223ec2fb0a9e179c3f544759f2644f2239c5f91d5d07b60f687ff18ca05146234287841a0a1c0cf44278bea3d641eec5d30c490f362e485d10c490efe6428d67027a385219ac63d0a6614ec1cb921e851738040b68dae832b065426c421184ca4ad2020cc41008231a2107c0750421033e86482e1041e033c00e42598b0e141419a423b8a0a1c6a087c6110c4e172c1634103820604240878d1e843b138c75141b18a9e40ca0b9c4b71b65031606482bf01f902960ab8155198d01b62ef8cba80cf019c0368223095a30b2036c0670e5601e419c80a500da0f1490883cc80db1cac2ee85db0986132403687d7112e43044019306814b1cac03c83390b8e14bc2e785410bba02941e283cd018a2fd47ac811d0c520874895823a814b1cac2ee85c70b9e226495d8f5922424302033c06702e6088a033c06710be06c40338e4f04b244cc052825901823b5c09591f1003a43048428055111509664678ed6814b3b5c41480a48457082493f41b180ce06c41159251044508ae0d8806710bd06c6098817380ce0e748d18476814b051c6574067800e019c05290cb0271029603380e722ae20c2033c1b1119a08ac6c383bf02e606c41ef88cd0456019c1ec82591da6390c6f28ecf192a3b2c1b980a5084e16ac48b86f901021b4212cc3df00ce46f441582590606245c1458895028e313a12cc929165a294410d80ed189d08ae18d91bd065506c60b983bf036208ac8308d8684570efc0b981b1045604cc90b815f05ca0964181828b1b6e051c62791bf065d09664948b2d14a226740768db7028e313c8ff91bf235a340412c8b5e866f18bc180830311a508ae18d815e83631e2490b81b106060bec47a41b192520bdc54f417382e606068de832e82e70efc3288d87077e1944256847508e621547a8817324b204a4095813321be06ac0d8801d065e098c11583dd0b160cdc315911f1de505ce90b818102bf057c0b98e46830319442568f51023e123c1828181060211f20c0cb2d16c62944501899d030218240768271212636dc6ee875d028e0a447fc8c4f1b860aec11882471bad21561df82a30646391a328d1990ca21e26063915710a915e62bc87888ca3466424784ad08e604cc08f92170ca2184446046518ca215e617d8301139506065968b6316be29442bc80ed1e5e465c0c04651965a2a7c5018b63133a1804456462f92520bf450144b98c2218ba25aca0308fb281432f8a0088f711f423d82ff10f111f650189cb05f2234a23dc92905e22a7a1dfc3bf0969104e118884c877f0efc2564217842e39b425c8e9a87eb0c3c10043bf9dca104c1fa88b10c7a0e7423e847b0b921744418916300aa19441eb8139077e021a209c3f5116220c4772863d073a11f423d85c90ba2458c328857307ae104a467ce4f028a365a457cfe10cc6199445743f587ea3b92466d0cb00de48943eb48cb919623321fac3f511620cbc16f821c87eb0ca4772863d119e15cc25a832f07ae1ab405d826107ea031c060811d22cd) (ReplayFast.packedGroup 6 0x260c18c863f0e662bbc7ac860f074e408a21fd06b04af13dc299802d14f218fc035c3f70c6615941cb9103085210fc03584a504ad14ce4c183190b0200b453c8ab709ee161c356890d03f2001c584848d06063c3c577930f0ebe1d6c34c866923b62e4412a9171160513de583845b8c9e1c82016c02d160e1c84015c02d160e00ac4f190270ffa02321e2c08d204d09368ab9062805b09345859275147600b41e291cd05f62eec2a243c58bca287c581424d8056278c2fa83c5160a141412643c5805a15f41e28aef06224c3c3ad8f090f9a260a1e2c0a30056278c2fa88470c1e189431385130a1a0e9c4688b890d6500b6584802b2202278a015c02b161600b457784a30c02001c58482f5061e260a016c02d160a0f145de8b06878b00ac390402d805600b43908b06805b00b457b8983078a243431e802b16160c448e684a5085214ec0148b08878b260c0ff802d15ee102c31e802b161617fc2be84c1062218dc16a91cd04260bc4873830f0d923f6424787230eaa0e342c38a9b20362c242b1854100ee4a9a016c02b161617fc13981270942407c4c1402b8ffa00ac583927514762bbc184802d160a00ac5839275147609cc07683c5121a0bc422d8982878b49d451d8585042213f435c8982805b103c01684a915ed00b60158b07130607fc7ee830524ea28ec13987d30d8e3fe497e8be5201900ae14680070c162c2429982f5005a2c142c4802b147613dc58184bf0ffa499457783c515ed00b60038b09130600b482d8a3a8e432c2c38fc00710b119be30787208c0b001c5648605158212243378a67026224ca337c71f0cdd093e18e824f206119be56180070cde2b2238fc00715922b0c33287ed158d1816302907b15951816003860481fb03f4064891e8c2f418c5d386168cdf1984565460595921984561408b83f6022a129c71f0d7219bc0b4825288b707fc30281c72631022e13982f10115116622c845b105519366c6864c926f09e44a0493385f6049470e420b8bea183c811862508b6191a103c20b040d056e0908123152d05560ad8e1f1bce05547224931893e0bec83f492f930e0bec30084a3240924b6068919e924b0bd44f8491f9ef63d62029c40500a524461cd922d0039241e09385e704e60bd43f581970e9214a493c490589fe014a297c6090a5d23fe0ff8fa68f0709cc06c913680af477c2b8820904ea45343c1805703de48021b0c4050ffd0cb6914902f0ffa103c18e8f71002a0d8439340159d720052168c1e3065a0b423dac7b51f8523e61f186448aa346ec0f641778aa205dc0f6407980f223fa2cec0790b39236e03c89048b7b01e42de48c180f2236a05ac0790169154e03c8552912f01e448843b780f20eda059c0790165222e03c888a912701e4799465180f2194221fc079087d204e03c881290eb01e4449439f80f20e7a424c0791181207e03c92868f2701e48b7422f80f208ba0ecc07903b1108603c842086f301e41bc43a780f20e9a390c07924251bde03c92de8de701e47d440c380f2030a03bc07900ed1b0603c8f448d5b01e47a8466780f247ba319c0792359178603c87208bbb01e48ae45db80f2458a2eac07922bd168603c85a08b9f01e486645c780f2433a2e0c07921a916b603c90d087d301e41f442c980f20b22038c07900e110ee03c843a8a9301e4356454180f2152229fc0790bc114de0ff86668a5f13042e087708a33048c94a44e38aca440a269c4ed2332290223ec3090a310f963a9847c874301e42c385350a8e0f920cdc6130b12066a00ac01500360e843c9417782ee1bda110c22112bd0f9648383e4898f03b40e38dc6898b09ec163406d80da48aa145c64f10e9056e145815b02c2367a11ac2352439130e16b82ea83170aac0c544518932402220bc6090de50aa630882a8878b0c2431943c3909220c2147c311051d0dfe23686c283970be42d640a993d627741a18a08811f1ee44508277100101e685b80790236434c85b807902360e4c29b852f0b5e01e485b85cf098613142e38fd321ee189203cc0790b9e171c19785d50c4901e62e785c70c4a01e404785db0a5e3b8c48f8a91082d023e47c90b700f20e2c2e785db0bba171c263845108b6138c7ac81cb00d244ac4924079811e01e419c853f0a5e02a41e48ee3091a247c40f40a9a16e04641c585cf0a6e1774261852f098a171c054891d039616bc98381f121ed02a685490b6811f23e42ee8f59216e302c2ed852f011e10f4771873109c602a48be83c2815342dc1c585cf0a6e14bc2e3913d0152072c2d792392176022400886c109a5023e89590b700f20ce429b8541098614bc262918b21ee16bc1bf83c5011e45348ff437f8a6e0dfc44b848c90b707c4983441790b62f7a06dc41701b5249629b85410a5e16bc91c882489c7138c5cd8bc7027e2e7248fc5cf0b8e2e32200c04b008a10023eec0c70fb92476006804701bd246e24480e692333a346f582b31d65245e00b80de92231594483c58707b246942d749058b3e2a2247dc313061a286a2a9c55311f5240e7f7807288af0dcc22b49018d7e1aac12e487b995621ec71248ff8c7a3d1a352c0b704d914b6296823910161a940dd44df87a6137a47dcf99095923e689d8b7f17ae05245ce42679b1e052465340b58ace161490f80b504cd23de9828e36845b08b420f489f913e))) (q (q (ReplayFast.packedGroup 6 0xac2f384690ffa2632046c305064a0c7418f800900fa00a4021899300fa0c14192831d063e00240148043000e2cfc1828325063a0c7c004807d0052010c3fe80bb08a602340fe802b163e2cf424785e725522abc50f84bf167502ee1828325001201f4014831d063e010c3fe860b204e189c2f9802b163e27d459d92a90c120bd42f74043808602ec06b80070c1618dc5a78aff0ffa2c9404686092162114481386270dda27ec2f982cb168d035e02180bb01ae04d43328afc826b179c3fe866504f218dc59184050eee14bc25f878881af001c4cb8665132902ee0038127092a07ec05d898901ae1bfc3778bfb0ffa264205dc007092a04d4093860b04f23ff417a81eb0ece182430380bb011e409c332898f046a269a0f5c945117a07ac4c341fb892a049c13c90530d9619b4823838f01ae19943fe8af081af0e3c82387fd15e5010e003825504ca09ac13491d9143e035c247804303f609e482986cb0cda1b247b9869903fe049c7e690470a423e1c0e081c70bb2279c5868b15121e0bd45ec41fb824e09e409a88b5207a230a09ac1fb0e2e2f84203898880870994135826901ae287c0038043132e22fc45d900e8087001c132826b04d2035c1c28a1f23b21614305863704aa09dc38886c70ffa096420a82c90bb2010c95e81350822246a164c9f715f62c841b08b4284b322a4611420f8c121b52072c2f505f222d205dc665129502ce2e78e76811715cc10740298176022c03e8009063e0c14059802901ca01ca107c2c904810396523895701ca0bd417c89b911c607ae813826304c2234404640e583fe19c451d402984ca09ac1348a1f01ae1d5c4dc802912ad02ce05d808b0c8201f4004831f063a0c9418287fd0cca01cc132826b04d2287c06b875701663bfc17c80e506b214441fc8f3d0c563ef41c1837d0906139c25e8e4281cb099450f875701660be40fd860b1ca6123c31d820f184607ac7de8633072a225c31080e504b107ae12a868d03d5083e132864107b222a41e8915b07ee1684241820f01cd02ee2548009064a1634914839d03020f9c1f580bb06f60cb2059c8c7005222da045c0b314de0c7c004807d011602ca0f5c955149228e447089b7145607fc17882ce811709a41358265000e035c4748a4d14a226fc0458a3e816701f418f830500e6001c4ae907b149a049c0038a51092a1ff404690271ff628fc931820080fb002418f831d00fa02cc0038a228167254412a80b304ca09ac13488dd03f2237450f80d7143a26cc80d82ff23c9035e50f860b03d502ce50d8665144101f606b80b3063a0c9418287fd00f90aee332896e80fb001c305825505760234313862b0bc617cc27e807d15020ae6332802c80fb023403e8a8d0cca2a1203ec60901da10141db8a9f13962a64318854f04e212fc60382cb0e5a1d3c35a8729057201f414887ea876f1014304845108aa1bc4376870f0cca25bc55389d30af61534165859b097a2f7215dc00712da2ac454e8a8b13a2401c31883b70c1218942f982ba876f03b43048007156218c427e86b9139e3be415dca7f154a114420282cb0dd9035e05980070c16002418e83250bea409c312838b09fa07cc06b82630df2234408c808d053e2ac454e8a8b14fe06840da8451154a4bb437840d78c1617d4312902701660b7c27e831d060a0aec7ac80d704de3be44e787fd011a25b43cd8a8a8577182c31d85d4846b103c2c487388167182c004826504d609a450f80b303d717d481386b30c4a046432340b384ca002450f8eff063a0c9418f80b3139e3cf4134826b000e08d415d8f7b0ffa07ac4a189cb138e27140e380ed08aa373215dc26b001218ac323860b0c4e0c9440d831f0b0a18ec3fe8d8700a508d600388d11fe207ac4a189cb138e23244e281c70afe07e422886f508b507ae0f5823505fe25bc5538a8d038e069c0768dba846b09c430384c1117223f447888ef0ee218c420292e70d6907ae60481eb034e22e426388f083d71f8454380ed1b8d02ce30591d904d209ac2c280070a0a4864021919b257a23447f88411095204d448d408f83d61932029c3251062237c05983b70469010e056809507be004c888400f9c5e33ec0ae8dc480130c7c18e80090f321f8c2558357139e00fc01d860b000e189c315844d204e208c2f184fd101e1f1431880531019002618f8325060a0024007800705f62002007c27906ae00f401c800705f622843dc8607038e15fc0ff845b0d421a7c7fc8f0905760804783816919c500261ab803900760c7c1928255060a002413c8007011e003c13b851f095221bc4218880801f09e401f80390f4e210c39387a280130d5c18f82550012001c0474009863e00ec19280390a3e1fbc32a8357063a0c14007866500e60994320879503fe00243e085f50c4a143434a87f3260e179413787f48013003c12a828d2392068c00480430f16208c178808e808700f401d853b0ee61f8c02188188a7707fc17a90650d921a6429d8bd90fe609dc448453b8ede09dc3c24009807a00ec3b487990f2a1eac178800889ef1eec3c9438589ee0e1417f82f511e513de54a892105e227ea22dc329065e0c14600402d805a29e412b8b0b087f163487e425793060c648e6825715ee048c250843f08b62c1c27b89e3250a2c24299c35526061d2227bc02d14f209f412b8af70246) (ReplayFast.packedGroup 6 0x11203ecab123b212a454f8a950c6a2ac450f8aa70c161d0493a807d14461ff435b8a8d14e610243fb86ff0dde1ffc39f89d308a6409a1bdc37b15150aee003896f057625c4330896885771ff41e782bb12d90f3e50f896b184e41ec4b3896912ca12444b1845518ce258401486b6857725a400382ba80bb016c02e83cf09f10fe61798f3887ef036469843df8b162aaa1e8c495005a2d5c39e8ada87470ef411c4235846a3b521cdc4df0b850e167ab809904810dfe30e884884eb047c13a42b986fe001c15c8abc86ff001c1becabd157600b43308abf143e2ae42aa85e50b0a43f4532897303fe309c1829275144e09e497d4321800e2bfc1bf8b01064228e493a837c8643001c57f832106fb0ae457e43218642001c57f8a7705f60c8453b8309000e09e41bf8b0115fe287c4c08af903fe17942aa92b286430c843f3800706fa2c02190c37f0642014457f432193c20c04320837f16020c8418e898114720c4c761437f800e0df612b8afe86cb466439d836520c20c6c93b832686cb0c6c25c9061100a09ac193432d84d605ca11ec0d90479083631983f701ae0cb400f400980120832066c00901990d5e00483848657002422c420b8012082a103c009040d00560048014862b00243da430f80121f3a17bc0090a110b5e00488d0819f002406740678012019a152c0090f010a3e00491808487002432d41af801206ba0b9c0090c8d05ae00487c682d300243e1415980120e8a097c00922a90386004824280c300243d8404b80121eba024c0090f59011e00487a8808b00243d2403f80121e8201ec0090f3d00ee004879c807300241cd402b80121e5a00ec0090039003600480608017002c25d8172801700ac6f84009801a002c18e8009008e01140c6832a801300340238045031a00fc01c803b0012056439386c2801b002c022803d00920034025850102d209b413a82a480970034005812f007a011402483d708021bcc136400d801618fc0978047008a012402580e1227a2edc34d857302d6011c02280e100160634097803d001a00e401d850107fa130a070c00b008e01140c6812f007a00e401d80e10a020bac16b816986fe04ba070c047008a06341958045008e063400680e1007a100409783d7001618fc00685490ade0a92005c03d0016001c152400b8072002c01f80070e4e121a005c047008a0634006800b02d105ae1eb85bc82d304b448e8830825f04bc4418047008a00e401d818d066224742a88168825f00fc01d812f089200f41be816b09461264446416b90ba126c4324169807600e418a412f825e011c025849d08b904be0238045001a002c01c803b025e0634198403d808e01140c6803c81130e9c7ac403d807a1b0c04481690079022601e846d02d6003400580390076022409686ad0efe0c0c90b408986ae00f41478045001a002c4468f930112210409686c303120bdc2368c630d5a02043c742f7807a1b0c0b4c03900760c54238880281c3037c20f403d807200ec070816902b205ac022803f007a002c0328f93011220bc17b877f060602041878c7085ef0a3c115832282d30bdc27280e1051e0d5c0c488a502d10d5e330816a85ef0a3c0b5803f00ca0d92070c3df008e00340708475083d0a3e93a803b008e01140c6835702d6003400580390fda04b414782fb02420bdc472830f91024aac3f742f7807a00e401d81691b36057466a428f801a002c0968047008a063440a83d1031205a601e8039007605a20b5c00702d60a3c23a822a851f1e2c022800b010e00e40b58047007e00f401d80650e760fe47c98839010230cc624815d031a31720b5c00702d60bdc3c5416b800e208c0908265000e1ee401f8065114215fc4118405116617fc45987b910460034005812d02d60c8c1ef87d905e60c3c1478f3f091e218c24e8876880b0d5c2c292751142084440084fd185505ae01e8039007605aa17bc7b90016208c17b81ff001a04b409083b30d921a642028f9310711016022800b0426021c01e80390102476c618824718a9095e330825682d336a467181691bf50f7e30883de87f31ee445081c710010f7e01e803b09890f464e787e3038e1e621adcfab095907a630381e8841b3c340958129073a129431e85870ac21504235820d06b624440578884876f102c31e82c38c1e148a066c0cd058604b2125c44104950e861398936870b17d43de853e86fb00e401f8883101210021bdc1c309222a4a1b0c165196d0d6624a8aa2865b446c1d0430b84f2180c80f420f824e102413c8309041e190c5d642f98c461f5a145c28b04410916055929282d709140b540b38166110c7f842f189ee223a167d24d0c550b2e051806b09590b260638fba84ef044c07acf7b22fe03d2138c11922ae3dec05f8c731c4210dc424425981da09c435c42359d7e0a4c6ca404d824a1fe402685bb0b7e19b48eb85290a424a720fdc30b0c06013433691d70a521484366861a83d703c422641358ab622ec3f5408d8c0e023206bc565072a161c35b85dd1026445205dc60b00521d02046c57f038e13aa021cdf51d760acc74840298c164994014402b897a36d2014c07d005209e4004831f063a0c941828043011a02ec82986cb0cda049c01581c5208d02ee03e8305064a0c7418f80090052010c003899d00fa02341828325063a0c7c00480290086)) (q (ReplayFast.packedGroup 6 0x392074c2650a1a2132072c29304aa04fc10082fd05f61b2413286db1425032e05b8dc9019646e431540cb83b60a4c08382d30d761a4c09f8da1019637040eb818f0426464c62640cb83e6032c426850d0d49032e11881491899032604580e9000e0324079829301ca0aea064c05105560c9460682410276065c0f78d8d046e427c7dd80170196032416181ba827725344a386610cca087c4a740e980a2022c1928ea9027605bc098814901d245e4643416f80a20c9475480f310a904ee0288325027503ce2138243115503964a3894d01ca1994132894a80a30c94079816f0422467c18b831300a2088413287ed129e26c417f88c4844326ac7c0818b8c1608943f2416f831605bc11b418b85563da479e91131fba062c110416f855602dc1648fbb1c2a004404a816f1a050906155832504ee023c11b4227a14a172c2e9822584861892079c2b101160aac1928225052603cc36e8d8d046d089615583250422467c1a38051062625344a789470cca087e613894a84230c2418982ba840b199433180071569022e04580f382260e4a045c32504220814155821f011e0c945d592e1016e46e46c180070c56429417382fd0af2099425b8d8d1e7a3604278808b01e5087e192820505560c9410f91131ed1087e1928f3d1fba0a2a108cd671ae20ac46904205856a08146a982b31a45081615882af1a3905fe1f7817e8407151c1f341e18632065a0d4c2e905123eea0d3c2fd21421caa0cbc5390ec1037e35980df002e472c06a415b97a218e431f863d105a18fc31e863b02b619841124135a19604d20c2c92b0cbe24a209ac139048a04d20bfce8f07de37b41598eb4828317442ed4135826a1cac3928141188904d66988c5b02921caa092c1990e3504565b28486821b04342f8917c821b45f42368b6481ab0a0498340a7a26a4c1a050c1f109b646d203fcec51bc205d4684405780ae0c5c957405792ae0c645294005884603b46c386e71a3e0a4468d4001800a000426580a3041a402a002c057080e132c3ba80010c6a01fc05080050ae6001c0538ab516ee26c431f82092332298c4828f4f16e9029e22f8057000e0014050807f014e082484e84871ef1029e0038b8301b2017c550400581aa001c050807f00ae101c26587750c6a1d0c0868ab516ee26c41b280051f3a298c34b80a70589043606c8191203613f43a786e5059d035649580a100ae036402f80d3800e1d0a053c7070ffe41a492b8b388143285450286650127001c50b407f80ae001c03f82d5172a412402f866d1fca0f9478e407f940a2d845b1854d120d015e10a8057150627b42aa898b03fe0c3433e405793da000402b8007163a24542aa8355024606443a484fd0df60e3c57a9071162e13fc7de8b1a80af001c58e85550c7e27b4000857304120d543a88fd70c663d3c4c58b1b162e13fc26940018002029c02b84fd00fe2c6c2c3821080ff00040508057057213f427f8b1700fe1d2437d809320e22bd203fc00725fe2c72000c0010686028403f86ff0dca035203fc5fb0003101c00080a700ae13f40508a750c7e082403f84cd02460434233838f071a2b2c1cf907101a50436336875306aa014457640d395ce13fc575407f800229d420380a70142035437086fb00fe101c71881a880ff146c2aa846704ea2bb2000c05701420004268807f0dc2034c06a8abe81a701fc3a486e10da6015c00084d10142133c0d080a7099604d406980d5880e0eb2069cb1d211201ec06986cb0cda410c58540d38ae23e9c0fb824080ff028403f8f2311fe262a03fc0a100fe3c8c37d8abf1f4e14a406a4001821a14a400086fb01a62afc06ac40724a5034e000810d03fe262c03fc6fb246d00060868203040a1474050827300ae17b438586850d5e045426b87cb208a0cfc19d8857024a0bcc14d829901aa034c0f3800100fe19ca086c0a10996043420382b9024a3e9c365866d07a21192086c10d014205fc08a413585ea04d20bfd2211fbe3e9a08ac6af04e62afc1799300821b02847918fa6814f028426580a709020434485876d14e9043626580a70902028474484cb014e12041a18557080e02840038114814f015c05085ed00a21d0c0538abf107e20ec4858aed080e03642ac81a70246017c1aa927b053a065c3a8874f0ea6127c0f385290d321b943448c9f083a05340868376814f155c053840706863a2408ace31127d029e42b8853122a2c7404081a702464bfc3bd8751030a1b5c34c83af044e087c0fc80a680af028408a8057121606440d44057822a05fc2a680a1157e117c02b8a75120e06a202bc05704122afc06c8aed09160c0484e8d7a822b02840f08407022907860f080a0842b001c58e417f814205fc15c81e1800e2c742f6830102462f0424a8b0a8353001c576417f82fe2bac0508adb08be121494280d915da0c0402f4191a62a406a0bfc407014204561a1817f0e261ba41d640a193be27b4050817f042a1c2a050c9df13da028438085fa814313f426589ed0eea155c1a183910fb61f7c39486d7208a0eac84481e101420dd408a81910d2619d40d486e1042b1bec2fd411593da0d0c2ab86d707220eac1f684bf0fe216442ba8a15022a1de450b41a9880e0d0c3a58109083106460c882150351100643c8ed687fb32b442f8d94879f128424d8b3c85c3048c232404585c2) (ReplayFast.packedGroup 6 0x168c05c87bf021e22b41c280ba816b0044197800723361844051888b1fa60d948e7884b10fa02d402a8113021e0aa44568f8301770bf439540b59fa63ec40c6812f07fe49fc0d3409f8c22004419780a3111601447e98fb106ca473c155858f000e046c8dc828f21a6025c055884b0b6249fc28285ad0b8243ac17e82c70a1607343868021221e0efc09e889503ba04047b682d106da0ccc10c8c8e8113028c3288011065e01443c680630646467c13e811705da434c425408184f60224811407d89363cba031c7ed024a1414003860b143e49d461383051ca6123c05d818309fa018c05a809f0b1e01f415d83a5214203ac1818081091a3252075c48f11ba042438c8f9f05c212a4479409f813e03ac09082fb147a22dc34e88a30a8903ae5d187570d3a1794075409f829e027c474809f022229420a7c99d0222230a05ac063074a02ec09280110ace222485a80b5047e02e40ca91b90fc9027e09081410e121b2c33682e124ca2d32031c1250fda018c93a8011013e1adc50c409f8fda001c2c7806300fa0aec50f84fd02121c643758669013e29b42f291f303424c8c85a88ec80c7004435b8062828309e40ff816e80c705040318c27060a287c003812509fa14140a7416f8afe071c27682531855053e13c81ff024230ac572877d15b905060318c27060a49d450f8007013e28d451785e50aaa03aa092c0bb002218ac1c387fd0679027e00886b680f70bcc3c140638c16394c2478c27060a001c092814104f2018c4be8605094e40444ba4063828209e405d8c270306182c729848f060a49d42c287ed143e0044003858f0aca4b5c2d78bfd0a26144441980b90f7e46e4811812110aa0b6460d86cb0d121a3c0a7817d00f6027c03181cf21d6302447382290cfe09720a0d27500221adc4a941258176309c18292750c16161450f80110146001c092895312ba25642b283950bca15542d78541017246e40fb902307424bea092c0110d6e287c003858f12fa25e44bb85e5097e1ddc1be410989fa141499340bb865e004605d8010802f0c8c02840118022005c05182cb085103de2e583dc816b18ec05a40e98266207a072c5c902810136249804c81b7124c0fd40cf80360f7a045c10901b501460288326810f18d420b407185ca033a035c2f30d15015e21d843480a7418c13f4017909e09a400b801104ca014c08c835f011642a2029c03d04ca0f0a00bc03d00ce004601e832904d609a416b862b02e600448cd88330b4a16a42cf90a50c1e2fcc132820b103a028c00b840d00e2080c46d819f0071005e134826b05ae18ac2d281730b3e028c00b874d0a920044135826905ae18ac0b991a3002e1cc47bd80a30b3e014a00bc26904d60b5c31580a30022183c5f98007007a11142d2859f00e20f6c252832311b60b94106891a8023028c134826b0c22004406582d70b92172c315817303d61d64078812508960f6c46d401184d6099402880570c220d940518011002e01ac16385cb050a13742cf85a5103e014a035c26b04ca014402b8011002e01ac1b28007007a09a404381cd0b0603940988c750d8212341e140e584d6099402880570022005c0358269007a0d9404381cd0b06028c02940878036004c0e481990e1a4bc404a83310aa6169c27040178c22028c39b80e3074e1c7400b823b021d0046135826500ae31cc01e806b22b248340088087083d01ae01e80070146019c243806b0919015e8e78611014617d410582f080a30ca401ec325016e0394134822700ca00f430885b302260cb4315832b01ed00f619280e5184e001c132803d00a202dc94991b90c5613f4074850d00ae05bc4ae89bf03c2298a02bc9b900ae065a0b7c66114b227040c888ea81bf037c481866511f6255a09fc9b9137a19944df40e5864a03947ee818b0be60e4c08d8a7c81cb014405b8325000e089c07240f3906e2852072c18d022616cc064c2a100e500f605b803d2526418a01ec0e504d209940798117019200f2072c5f500a2001c0c5852b00a2001c0c582a081bf288c186895c81970b5c97540c9865a18ac1c1808b854e037a030c061054a18aa028c051022e0e4a028c227064a022c7bb80511fa61a92028c0510116467c065832505ce3ddc17480070556032415592e1046e464c05b91b921720cdc31585a90e2a12cc0bf846d0b69032e00383250556032405b828905ce3ddc970818d237208dc16f862b066e16a438a84b71231032616481a88117001c0458325009d022e028832501163aa406482ab01963cf473d81c701ca09945ac813b82762d7432f8b5a8277198c3328b7481cb273c079847b07f619843248a0e8197014404580b7019609a4032d19b00ca046c3e440cb864a3aa407980e48117032402882ab064a09540458241019609e496686c90d8e3dcc7fc813f027607046c68f3d1f0e065c2c0857b142a3f244f9832b233504ee05b813a827f0aac05b8fdd1e7a04ee402823681970aac0658fdd1e7a1fa44e740cb855602dc065819703de363411b8e810226427c0e389cf05ae0bdc31540cb9396274c33089d48117022c19280cb01e60a4c4e589d30cc219944ea8c2713a1032e05b8805019203cc0ff805105560c9412a80cb03823cf47ee813b04ca11ec1fd86030936300a09dc3251fba039645785788197032407982790116014419280cb0566)))) (q (q (ReplayFast.packedGroup 6 0x80e003847883fb001c7f041fb800e3f3a0fcc007114d07ce0038b5e83e3001c4e941eb800e2a520f0c007142507760038a9e83b7001c59641d9800e2ce20ebc0071669073e0038a5e839b001c4d641cb800e2dda0e4c007127d07060038ab08373001c5a741b3800e2dc20d5c00713f506a60038908834f001c490419f800e24a20cdc0071631066600389ea832f001c4894195800e2a020adc0070911053e0f181dd1ccd02ee05d842c828304cc0ad40e7826a039a067c007019e2d8c24c8b38819f001c24d84a3165902ce48082d280b34994254861300b1014e02980630165014e02982d5002d032e8db862a8167014c16a802f002d021636580ed093204840c490dc81031834067402f83fa00bc04287e50bc617cc0404085805e07f4247830d0cca014c039860b03fe1ff4059808524ca27e2042c66500a601cc042802f061a13f40a081fd0c421ff40ff848f0166032c30480ed0c16114c83286c70dde10c421783510806066c9328b4a8197182c9328b22816719943468175124900be0fe848f0cca014c0398279061a404431d85f500a6182c81180b303fa123c186866500e6021427e814103fe0b54065926520b22c8c098802901da182401782fb0d4e1b4412386c48197129c21c843303362d2a042c60b17ee18942f185f303fa0206332805300e607fc247808117c21ff480140818cca014c039808105ea27e44f48a07094e12fc3bb89f081031994029807303fe3f543638fd90dde1d545c88b45161e129c2288b3080a7416c18680810cca19840ff864100a603cc83286c71fb21d54042809b163609cc33286611f1619f45b98ef917010216332864101e60bd43308b1b17c6409433e893d15d6152c5c081b30be6032c26e8263010a19ac19788d50172007a029c0810c221994330902308a6014c1bc8b1b16a2418c2f3840706b2053a029c0810c22408c5fb838b04f617d433286610c82026c4988b510c7a13dc19e845d058e0464029419187523ada0c7cef10a31062e0918f05071d05fe01e801c82fb08c43ea4175893e083a0b7c1b9122e2112006c389017200320a8c15110f612bc41a416d82da05c466740fda2ae418c07e416183b22a42074c0e905ca01de03b87350a81057e7dd832e829f1b849204125860a0142000c69d0002248a02cc7fd0b1a0e74914801500b2446498e8726822b341c65d829519f1044630f83a6821f0764313410983f20232080c0d900bd03fe2f0801506ad03ae1b9836722ea326a071ccdf02ea369206bc5690aee05241cc40bb9cde399414b8eac806b3434013814519de38cc1238e34804f35846ab824719710076028801d041202ec85380b122d60b8c8f18f59234646646c682c90c5a45e42b9863f2196047c818800703060b5407183350cce11dc2ba83bd069246ec07f8027006a12cc2588df102ea344a01ac02d01ae3d3c06481c3096a040443680d90cbe0c046a88b5c804f009c003821310ea032402180eb046a12dc1b9802d01b232ec6ac80351ac504065b18f13165903ae25a80f3096e166475240e38c5607c417191e31eb23634164862d2062001c7cb91df217a13640dd82a7022a088c76b80e3027e37e474982b31d8102ee30c801d865e007405d91df1fa614b200ec2090472202c32e866b0039038e6cb82931d81030e5b081c3079d02ee197901d23c6467a02ccf71015e01643a2406da456177c658816100d9026e59b8b350cc22caa00ec15902523c7c31f848d23e211dc00e85c90ba2102c0d580c30fae00ce85691a28047040401d8bc50046026c01980eb1eee30bc6db85cb0ba6030c1c0409b804600f40af40238046026c01e810e8137008c01d82e30252379404d8c4f0c464c1c071402380660424692803b1bca0e046db80230175043e1c08db6821300ec083d1e3065d040601d8de52196313c04dc149028e34948f18db6806700ec0958de5065e478c8bb80bb1a49008e6eb8ccf013600cc0118de5042602c48bc8ddd020e0a4c0f18fd3020219ec01a82ab119a373a080c363051e37dc1b9836f1be60ee46f740eb9bca084c6eb8ccf0136478c6928ded049203ac0588ddd020e0a4c0f1825b0d523f047a582ab02fe22c47e98f6e81d7379405dc149189d00ce01986d8816b035c64440a39f1a496c2d8409f86ca027c15d80a30102473c003899900a226744a3855502420c141aa8fd107f1020604f91cf0022018c2c783650c22001c04080bb0a0a160c8798bfd2336192c96b85e30a96114c05a80eb05760bd43f587510e9e1ca43728101130a0d0445e4101857609cc33089a5118a25fc506876a81d7268c4d8898912fa111c24b86011f45020605180b500a20c14008856717fa020433083650576018c090818900d603644c540bb86ca0aec05191cf00c6001c05a827300a20c1405d85e90cc2072c46240bb8576268c3d987b7135226c4461857d0bfe126c44e83710ca502d60318007129a19844a740a381461942040c0a30c22001c05a8081129902d6003806313620d9415d88071351027e0288011065e0d948e78089000e3f4c04f80f7214a431415e80e1237208e405582fd1a1a00440039280813f00440448007013e4a04008832f000e466c7e98365239e022405a91070e1a06ec0e6810f1a1a044c1d182fc816b18ac8cd861100220cbc051888b1fa63ec41b28007016a) (q (ReplayFast.packedGroup 6 0x72c21f80108053075c2518609039a424c3ae86ef03e611440cd401183ae182c0e08073061205840f992650372049c11f82010399003e008800f1a1e058c76240119c7a33a40bc8e44801f059c77b400580220012005c04100a600b2002c029001e00142fa82df0a06016c005831b209a1844975803f035e0f0402a80bf04e2430c1a9405584f6223c04c88d8801700a4002805b0062003c28182df060a00f412a80c9064603d413e80a700c2019c814862b2056026c27e805501da0424005818480cf019c20d8bf680cf18fc088403f864603f482682430132223a007c00f04c20014014803d006200fc8149023210622ac852862b2056026c87080f901923ca427e911f0342018402a857f09da1c647c486eb0eba47cc07687d100162d5a01fc029000a00fc02dd063233e0c8a01fc029000a00fc325806d0645003e00285f50052003c065864b25d600fc831400f800a098c1308029060a00f412a82ab011e0c8c80e91bd203a047c155919f1ef60a34018805b001e04ec0e3806d2052019c04d80cf01da46146e8406da2d24072007c703039607e40f985810c06126c03e875f1fae2d640e381e909da003c128836b09fa079c048862b102e0b5c789809a80b717d481581190481015609d8b58808306fc38f82148063084c077402583ba0812002c025000a0044014803d02b200c4639841f026e432c44f81130bd6034c0ab82951a5900c60128005007a029405690cb012a03ec46f4025804a00140088029007a46f4018851f095a11b4033910b008100c60998025002200a401e80c51b0e456484080c7063618448d1806700b60154136870d1d721f74291884f040e42ca012c005002200a401e8025006246f4899851f021a01060ac82f900d900c60aa84a520d6039a012c005007a31cc3a380250846107c41890cb03aa213c105889f02160e9421e809d020a1b7c61183f0804b1d1c639860f000a0044014803d237a04cc012831b01e20afc38687fb02621f74291807502b21f5c116884f03da00c485981ef02dd00c62f5804102860d82012c0c7237a31cc2118005002200a401e80e918e6009473b810502b203242f58899030e062401680d91ace32dc166803102ca463423983690b6e35d2074c01111f23be430780c71cee189c3158133007a104c26c884d0e1a477c11987d7045a04bc07440ef8432266a04ccef90131034e67a81571c1501b62f588f726160a54373815d19e9001603690cb01a608c409c82090636098c1308011005200f40778005214a18ac1768307105204743c8844d20d6019a077c06d2196034c118813904120c6c1318261002200a401e8005214a18ac09682ed0f22191422680ee800b03240ac82d71fe242a404d85eb000a05142fe412d8052004401e80d304c604e418d820900da056431f8335102608c485282ed025a0474097814788da02ea077c0c902b2026c84e800480db034c09c803d02a201b410490a505da427408687d680db034c09c820902a2429417691bd063618fc0088029007a05640a3806d0fae233c3228d87025e03bc1198076828f056418080c91ef620f404d80cf01da051a0a8c0d30272082418d826304c20044014803d05ae3fc40a88159213a164c0364151841212b484e822c8273004401480b680db3314149806c81a700440fd80d30cc6087a069c02901a500fe1c5803e825f361c8a9862b11f213bc8d0412d8c4601a4060812d21be44ca01fc119007d044e0f7817c8137026c071c0e303b6198c0ec40e38cbe199459740df8422037a019c64f01920d940ee401f80a200cc07191a304162e9c4558fb11fa6044c09787bf003e1cac0a8820c81c700cc089818d01563ec47e987bf049642b2019c0e3041608dc01940e3826a038a003d0cb083e09148658007030204e2003c2450302001c8d1820a828f31440a38db881e7056c0798130840b2a841028ab283bb077433186610381077626481dc830b0614493422b879e08e2114c2bb131e261c234899483fb343401382931a0a39fc1238e96837f2c6c12b819a82d3198446940cb841e073a05bc20d0442198c0fe40b582d202e405b40a980c60144191822b037e143406583b0803f006418e90c91fa600f429681b70c7e1cac069821f0cc2068c05a80a3017602a435e4019863a43247e9803d0a5a06dc00c872b0176024c10f4019807a43247e9852d036e423400c906b1e1a007a0b6c3c702b3024c114401fa0d60564025884f211a3f4c7d890ad214a18ac1768071010214542f98344803318fc08982c92192467c7dd803d0dee3ec47e990d300320a2429685f306960bb4425801f109e1cac41a92270b3207ea05bc0b70156209a011cd87004503ce1728632814b118c05288f4812703cc33286630125038e443816d01c505c61248e0719de05c4727424990e221fa121c27b0c22093416342418c1a0bdc312423f8d9619b4894423b880e12545f0423996a212545b04007a2d2001a109c213039a19844d74161838209e40e74007800e058209dc0070275026e003809a846f001c32c40f3800e03ca0c2c007030908d6003882c8193001c06440df800e037a09fc007027d08a600384b48153001c0544227800e21520eac00703a90896003842a8443001c5ca421f800e0cda10cc00710d9084e0038868841f001c150420d800e15e2105c0071521) (ReplayFast.packedGroup 6 0x235a012c01d005d002e026802d026201640178051060a060c016811f0432024c012807b0015013e00792ef25ea432c0608176805b00b401740118b8a0042016c01f009a00f4016805100d618ec32a888b00ba013c09e85991129013e01e80b121962014027405d80a2195432b831f1f623f4c01e83d3236e434c05c83d90c4e1c9c31585f320d6109402e88110e5501ae028802d009a0c8c0128093043218440908bcb111634b406c800a80ab00f485691b9087a02ac027c4d50b3217da016c02d009b02640318016805b00bc0169229014500b6106804d00aa00b4051804f063e089c03582f303fe066411d809480d707c489c906b07ee065202ac0550c5206aa02ac30105e607aa026c121024608d418089c8806701ac427402d805a0714019820d005a1ff4031905b0a9e027402a89cb150a17a40c54033805a1994031402d805a198401686cf0942197c09189cb0132286c151804d0a6500b601980250cca00b45024033806627541108aa102022a0a019c2210066281424a8055061202644e040338442048c2f4802d092a3cd47d385f903c900b6019802c80db07240cf8197034e11840d440099e1e1294004806d109d02be1f580af07c102b6205929921f502a621d84ac814f163c0b640198b1e0062001c0a90005029605a80028147163c05b409f81e6000a012c58f004902762c780de8017163c005409b8146000a04cc09f0005018e031800280cb019400140898112000a04ac58f027d024e2c7815880bb163c02e40098012000a048c4e30005023e2ce800280a7014c00140879096000a042c5ab000501fe2c7920680fb47b400140758346000a039c935000501be0b9800280db402c001406b8852000a033c58f07c50186351800280831adc00140318a0a000a014c587000500562d880038082000c3fe803080070104014845f0006108c82d807302ea093c00a4055824e015202fc5d701c9015679a82db0a3a3cea029c5651181005600a8a7e809b128428b851b104100a600a8029087e06fa014c02920f6014a018c01515e100a6012804d0556232c02a800300522cdc5b080850a8900a6026827900aa180c0148b2b0946048480f803080ab1ff4020404d809a014c03980150006015412b83b51635015600a8003094e21ca029c01506410136039801500060d945788a7f20b624bc58d4041802a06fa017c06700a100560268121002a06240298041009a00bc00185e705f60154068805f14c2403c7e3893d1fb21d5414f87eb036a2e0202fd06300a50156026800305f6014c020802f002a179c02f814d16a21a1c34286e51e46428c2a28b3706f201ca029c041009a00bc0018015142a3f940c4812100d50136017800300a601cc02691990582010450a893d05fe406c3a787490ea61b9437d8689142a00547f281892092141c0a68b51166e047c02a4053809a014c0304067800a0cba030c02f002a08ac0208b51080e0aac00185e70c6241ac03081892092048c37f87050d22477c4d7831302f649bc0a581d32032071c1568e7e80a701340178003002a070c029866100c3000c00a85e7166e114430480ed0dda40d43718093125a428a029c2ab005e000c00a840b0c1e178402986611fca0154028913310a20b941a68d7a80ab080c175803a80a7183c20585e1005e000c00a8661202e000a026c025005f41ec027831f00e60c7400180150bce1ff4114802f000600542f38a8b06f62a4c22a84510dda3e7c371872f21461494068808704de3d6480340418052005201fc63d0ca100ce093890705ea09cc28e851b05ba3f7c90440158066005459e8407167a048c01f8a9d2332293c4cd80410ffa093a020c313167a2d8411592950c064b2201fc00305f6063c5b087fd165624c44cd40158006179c01f82d505f601045278fc708fa0c247ec8b2b0eaa1d8c3fe840b0fd62e445b0851703622d543018653072e0edc247801508fe165c06688f9064601bc03f4041807e000c17d803313361d941d985550d8e2d5437286b10be647449758a0108a609cc11e9301067206847db403f80662a7410481c3007e33dc8cf901d000a041a01fc0330412000c500909d060203640a98d7a8067266c0018927060615742f3876500662cf493d818b01861ff459540338006249c2ae8765153a422c3a48ef5038600fc5278fb3006500fe00189270aba1d941b28a9c806710fc5b040298cc2000a008c5cd0c4d000e0088029000618540e54003800607cc0dc812300660c5c01f4033806607cc00181b906220132014c305000607cc0dc81230052070418e81cb007f13a40cd402983e6000c0dc803f039e004406d8028807f0c140f9800303720c6c18f81c1009a072a001c1f30006004424d80298ffa072a001c011094a073401480111e1a047c01f81cb0816000c0d985ff21261d6c7848041038204a43af8fd700e607a41a882831e4219ba014c0111e1a047c01f81cb0816000c0d985ff21261d6c784804103820c6430e83790636078444d80291b09010601f81cb063200441858537039e0de40f0403f8ffa00460f98011039e073401f81cb03ae125c3008041038218bc0f0835d0eb63c243ae86e50242418c1fa80d10b72428c0cd4041807e072c0eb84970c02073400881cf05820784849875d0dca141c0cd403f8022416c0e7402981b2066a008c2ab0052))) (q (q (ReplayFast.packedGroup 5 0x10fc256860f0002432431f8003023618848c18047008a224c1448009031a00460588018801300e4014808f00de02ac1874003887e12b4307800100a200141b290a50c4e0bb429a8003010e0184402839a800718fc256860f214a468c29190c914b60d6c033807f031900060018051220e0b8c00283650c7e3f4c7b7801b21be037400880010c1e3ec47e98fab00ce0ef486980d7084a17cc02b862680030144171863f0022183c00d90df01ba441c1b282c900063f4c7b78703000a049421f807500fa464c01080090082027c05d81df0002004c00a91a30896113410b83d3020608741a78373096e0fca00ac62101520292009c62b236e0052008c0510036437c06e90ad087e00940098005003a464c200862b09fa000c1728365024a18fc835884f025200ac008808f0776012403d401180a2006c86f80dd215a10fc0128013000a0d940018fd31ede0b240088033014d00460288005002600748c990ad087e009400d90df01ba0044200401380a242b4315801b21be037488383650592000c7e98f6f0e060b94002843f0c7e0434256812b0056051c00981df00460adc0188093010a014c047809b00ba007c63f8e9d0292358200fc2d30d7e1aac35d868300420bbc00f867904be34340138217043602f404580ea806302c4412401b9f623f4c001805105ca001421f91e300b606ec0db85f30ada0074296810d22f20a3c05880690c56189c26d860f095a01e41eb88608007478c00d8051220e0d9416482e505c6001421f863f00b6000c1438fd31f62477c0e88ef90696004c086846f08e2213c00e9193006246e431584f309e202ba018c3a50c1a14fc7bf80970172024481680a701ae0fa42d6886b006e009437e83fd029e040c22b86770d02024c0ce80830229004e05d80130172005404980308027024c0324001800205a403640038326004c00d805105c6001431f8fd31f62477c001917722f20a3c0588335003a06b4117862b021a45ec1eb921a80073f4c028843f00b6441c171800506ca0494001809502fe043404981fd043102567e98845076e3be4856862b09fa01ee09d820f0126038c12c821880ef0104427406b909e0eec03b4023804600ea031c60f0bea1784087919e802b157c00a405da416064415c404d81fe002a00fc1e30165001e00f800720d604d40b8404382b60502019c20f0b32010a003c007073a11fc2058787062a03f40054007803e001c1984025891e468c1118a9b009a033c0d2803d002200cc25c802501c61264251892b14a6149c18180ed1ba500ce0059083002d0046008803280b3018c1e2843f0015013624792b7044500b67dc85950ae6) (ReplayFast.packedGroup 4 0x1c21f91df00a2001483587d721964af401a82188007000c0174007826241ac4184003800600040058131000e22ac8db8054800700bc006907b0022000c000800b04ee3c3c786846d00120892001cf0f1e1a102c307907b002211b4056800f00060c8c027400388da18f4028812902d6213c001886707aa01aa007c63d002201a4865804d001e147c094800502bd0046008802f20c6045c16086170a1e434c0098131000e12b402f837f0a62150c021906b0795004e01f801186ca002a001c02f000642b401e839707da3f4c000800b001a3d5412281170a1e0354016816f0ad60f24050862a801b000400590ad1155000e00184a5081618f4000800b06fe002400382c92445002631e8fb1000210840059063002d000e3fe80588003014400283650c7e000486480030c5603dc1e690ad05da183c227853d041201cc29181bd0012460c27a92d103ea0b5c85480108013000400340038002001c004800300023c32004c0510002000c01d800500ee000c0258009215a0d9484f843f001a13f4092807a801b000402890a505da0d94040913900e100260288003009600041b290c914b613f40028125087e09f413b844f233e216c2f082ed022e4a4c006860d03ee14d4030820f0432038c09d808d01da071c2cc8dca800710fc256806300a2)) (q (ReplayFast.packedGroup 1 0xc8c08b8f610c76182c2e3400380a200bc000800b000641ec02d40038006001401e80011fa6002c0988f59214a109c8db80e120d613ec13340058022) (ReplayFast.packedGroup 0 0x5e00040058089005e000c00880510002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25284 : (runProg 6 (evenMask 217) (s25284,get4 s25284 0) p25284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h87 h92 h94 h96 h103 h106 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25284 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4364,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1039 53),(R Z5399 u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2082 u112 112),Z6460,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3011 57),(R Z7297 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4656 u112 112),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1271 121),(R Z5549 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2382,Z6826,Z2382,Z2382⟩,⟨Z3375,(R Z7588 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z554 4),Z5129,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u14 Z1519 14),(R Z5767 u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2691 u60 60),(R Z6978 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3738⟩,⟨⟨(R u15 Z731 15),(R (R Z5269 u87 87) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1857 68),Z5978,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),Z7139,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4166⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4414,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1098,Z5427,Z1098,Z1098⟩,⟨(R Z2162 u46 46),(R Z6614 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3092 124),(R Z7373 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z347 4),Z4704,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5571 u112 112),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u15 Z2417 15),Z6863,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3539,(R Z7650 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z5170,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1592,Z5791,Z1592,Z1592⟩,⟨(R u53 Z2728 53),(R Z7043 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3793⟩,⟨⟨Z864,(R Z5299 u87 87),Z864,Z864⟩,⟨(R u117 Z1914 117),Z6118,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2895,Z7179,Z2895,Z2895⟩,(R Z4222 u87 87)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4512,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1127 u94 94),(R Z5472 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2224,(R Z6738 u94 94),Z2224,Z2224⟩,⟨Z3158,(R Z7448 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z418 65),(R Z5067 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1388 u92 92),Z5672,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6904,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3586,(R (R Z7727 u46 46) u92 92),Z3586,Z3586⟩⟩,⟨⟨(R u14 Z660 14),(R Z5193 u87 87),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1726,(R Z5822 u112 112),Z1726,Z1726⟩,⟨(R u117 Z2748 117),Z7079,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3854⟩,⟨⟨Z917,Z5326,Z917,Z917⟩,⟨Z1968,(R Z6194 u94 94),Z1968,Z1968⟩,⟨(R u57 Z2929 57),Z7206,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4256⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4614,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1219 96),Z5505,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2316 u46 46),Z6784,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u64 Z3267 64),(R (R Z7512 u92 92) u94 94),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z490 u106 106),Z5094,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1484,Z5697,Z1484,Z1484⟩,⟨Z2610,Z6929,Z2610,Z2610⟩,⟨Z3707,Z7797,Z3707,Z3707⟩⟩,⟨⟨(R u15 Z712 15),(R Z5223 u87 87),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1815,(R Z5849 u112 112),Z1815,Z1815⟩,⟨(R u117 Z2780 117),(R Z7114 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3885⟩,⟨⟨(R u4 Z986 4),(R Z5374 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2024 103),(R Z6336 u46 46),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2945 121),(R Z7248 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4376,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),Z5406,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2095 57),(R (R Z6520 u46 46) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3015 57),Z7304,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4668 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1280 121),Z5554,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2398 u78 78) u112 112),(R (R Z6835 u46 46) u92 92),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3456,Z7597,Z3456,Z3456⟩⟩,⟨⟨(R u4 Z561 4),Z5136,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1565 15),(R (R Z5772 u106 106) u112 112),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u124 Z2700 124),(R Z6992 u94 94),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3763⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z5275 u87 87) u106 106),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u68 Z1863 68),Z6000,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2843 117),(R Z7148 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4182⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4474 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1102,Z5445,Z1102,Z1102⟩,⟨Z2204,(R Z6660 u46 46),Z2204,Z2204⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7398,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4714,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5576,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u103 Z2441 103),Z6872,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3547,(R (R Z7688 u92 92) u94 94),Z3547,Z3547⟩⟩,⟨⟨Z644,(R Z5176 u112 112),Z644,Z644⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R Z5796 u112 112),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨(R u53 Z2735 53),Z7053,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3805⟩,⟨⟨Z885,(R Z5305 u87 87),Z885,Z885⟩,⟨Z1937,(R Z6132 u94 94),Z1937,Z1937⟩,⟨Z2904,Z7189,Z2904,Z2904⟩,(R Z4230 u87 87)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4566 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1137,Z5482,Z1137,Z1137⟩,⟨Z2237,Z6751,Z2237,Z2237⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7470 u46 46),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z5074,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1392 u92 92),Z5678,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6908,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,(R Z7748 u94 94),Z3594,Z3594⟩⟩,⟨⟨(R u14 Z669 14),(R Z5202 u87 87),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1761,Z5827,Z1761,Z1761⟩,⟨(R u117 Z2752 117),Z7086,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3873⟩,⟨⟨Z958,Z5332,Z958,Z958⟩,⟨Z1973,(R Z6254 u94 94),Z1973,Z1973⟩,⟨(R u121 Z2933 121),Z7218,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4624 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1226 96),Z5524,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2321,(R Z6796 u94 94),Z2321,Z2321⟩,⟨Z3331,(R Z7522 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z500 15),Z5100,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1496 u94 94),Z5703,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2634,(R Z6936 u94 94),Z2634,Z2634⟩,⟨Z3713,(R Z7843 u46 46),Z3713,Z3713⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5228 u87 87) u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1827 4),Z5856,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2784 117),(R Z7119 u92 92),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4124 u87 87)⟩,⟨⟨(R u68 Z999 68),(R Z5378 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2028 103),(R Z6362 u94 94),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2953 57),Z7259,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4392,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1070 u87 87),Z5411,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 Z2126 121),(R Z6542 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7334,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u15 Z289 15),Z4676,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1299,Z5561,Z1299,Z1299⟩,⟨Z2402,(R Z6842 u94 94),Z2402,Z2402⟩,⟨Z3467,Z7620,Z3467,Z3467⟩⟩,⟨⟨(R u68 Z574 68),(R Z5153 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1569 15),(R Z5778 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u124 Z2709 124),(R Z7005 u46 46),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3780⟩,⟨⟨(R u1 Z817 1),(R Z5283 u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1879 53),Z6046,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2865,Z7161,Z2865,Z2865⟩,(R Z4190 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4490,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,Z5449,Z1114,Z1114⟩,⟨Z2214,Z6715,Z2214,Z2214⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7413 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4730,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1347,Z5582,Z1347,Z1347⟩,⟨(R u64 Z2460 64),Z6884,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3566,(R Z7699 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5181,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),Z5803,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2739 117),(R Z7064 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3829⟩,⟨⟨Z901,(R Z5312 u87 87),Z901,Z901⟩,⟨(R Z1949 u46 46),Z6144,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2910 u128 128),Z7193,(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z4240 u87 87)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4582 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1154,(R Z5492 u112 112),Z1154,Z1154⟩,⟨Z2241,Z6761,Z2241,Z2241⟩,⟨(R u64 Z3216 64),(R Z7491 u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z440,Z5080,Z440,Z440⟩,⟨(R (R Z1419 u32 32) u60 60),Z5683,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2576,Z6914,Z2576,Z2576⟩,⟨Z3620,(R Z7757 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z5208 u87 87),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1765,Z5834,Z1765,Z1765⟩,⟨(R u53 Z2756 53),(R Z7097 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3877⟩,⟨⟨(R Z968 u87 87),Z5336,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u103 Z2005 103),(R Z6280 u46 46),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u121 Z2937 121),Z7224,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4634,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1239 57),Z5528,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2330,(R Z6808 u94 94),Z2330,Z2330⟩,⟨Z3341,(R Z7528 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z529,Z5106,Z529,Z529⟩,⟨Z1505,(R Z5757 u106 106),Z1505,Z1505⟩,⟨Z2646,Z6943,Z2646,Z2646⟩,Z3721⟩,⟨⟨(R u15 Z720 15),(R Z5234 u87 87),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1834 4),Z5864,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2788 117),(R Z7128 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4134⟩,⟨⟨(R u68 Z1012 68),Z5386,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2052 u39 39),Z6372,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7278,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4400,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z5419,Z1088,Z1088⟩,⟨(R Z2157 u46 46),(R Z6562 u94 94),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3039 121),(R Z7356 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4690,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1310,(R Z5566 u112 112),Z1310,Z1310⟩,⟨(R u15 Z2408 15),Z6853,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3531,(R Z7646 u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z587 68),Z5159,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1573 15),(R Z5784 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2722 53),Z7038,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3786⟩,⟨⟨(R u65 Z849 65),(R (R Z5292 u87 87) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1907 117),Z6070,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u64 Z2879 64),Z7173,(R u64 Z2879 64),(R u64 Z2879 64)⟩,(R Z4200 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4508,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1123 u94 94),(R Z5465 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2220,Z6732,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7439 u92 92),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z5059 u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1364,(R Z5666 u106 106),Z1364,Z1364⟩,⟨Z2472,(R Z6897 u46 46),Z2472,Z2472⟩,⟨Z3579,(R (R Z7719 u46 46) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u14 Z654 14),Z5186,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1712,Z5816,Z1712,Z1712⟩,⟨(R u117 Z2743 117),Z7073,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3837⟩,⟨⟨Z913,(R Z5320 u112 112),Z913,Z913⟩,⟨Z1963,Z6174,Z1963,Z1963⟩,⟨(R u57 Z2918 57),Z7199,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4248 u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4593 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1186,Z5498,Z1186,Z1186⟩,⟨(R u124 Z2276 124),(R Z6769 u94 94),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3258 u128 128),Z7506,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u14 Z459 14),Z5086,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1470,(R Z5689 u112 112),Z1470,Z1470⟩,⟨Z2601,(R Z6922 u94 94),Z2601,Z2601⟩,⟨Z3677,(R Z7772 u46 46),Z3677,Z3677⟩⟩,⟨⟨(R u15 Z708 15),(R Z5216 u87 87),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u103 Z1797 103),(R Z5843 u112 112),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2760 53),Z7104,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3881⟩,⟨⟨(R u4 Z976 4),Z5357,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2012 103),(R Z6312 u94 94),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u121 Z2941 121),(R (R Z7238 u92 92) u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4308⟩⟩,⟨⟨⟨Z225,Z4648,Z225,Z225⟩,⟨(R u57 Z1248 57),(R (R Z5544 u106 106) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2344,Z6821,Z2344,Z2344⟩,⟨Z3355,(R (R Z7578 u92 92) u94 94),Z3355,Z3355⟩⟩,⟨⟨Z543,Z5110,Z543,Z543⟩,⟨Z1509,(R Z5762 u106 106),Z1509,Z1509⟩,⟨Z2662,Z6956,Z2662,Z2662⟩,Z3729⟩,⟨⟨(R u15 Z725 15),(R Z5252 u87 87),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1848 68),Z5957,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2808 53),(R Z7132 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4158⟩,⟨⟨(R u53 Z1027 53),Z5393,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2062 103),Z6414,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2979 121),(R Z7287 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4354⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4366,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1041 53),(R Z5401 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2083,(R Z6480 u46 46),Z2083,Z2083⟩,⟨(R u57 Z3012 57),Z7298,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z251,(R Z4658 u112 112),Z251,Z251⟩,⟨(R u121 Z1274 121),(R Z5550 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6827,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3413,(R Z7589 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z555 4),Z5130,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u14 Z1520 14),(R (R Z5768 u106 106) u112 112),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u124 Z2694 124),(R (R Z6982 u92 92) u94 94),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3739⟩,⟨⟨Z758,(R (R (R Z5270 u87 87) u106 106) u112 112),Z758,Z758⟩,⟨(R u68 Z1859 68),(R Z5986 u92 92),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2833 117),Z7140,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4170⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4416,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1099,Z5429,Z1099,Z1099⟩,⟨Z2189,(R Z6616 u46 46),Z2189,Z2189⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7384 u46 46),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4706,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5572,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u15 Z2420 15),Z6864,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3540,(R Z7674 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z5171,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5792,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u53 Z2729 53),Z7044,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3800⟩,⟨⟨Z869,(R Z5301 u87 87),Z869,Z869⟩,⟨(R u117 Z1917 117),(R Z6126 u92 92),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2897,Z7182,Z2897,Z2897⟩,(R Z4224 u87 87)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4558 u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1128 u94 94),Z5477,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2225,Z6739,Z2225,Z2225⟩,⟨(R u64 Z3171 64),(R (R Z7449 u46 46) u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5071 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1389 u92 92),(R Z5673 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6905,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3589,(R (R Z7737 u46 46) u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u14 Z663 14),(R Z5194 u87 87),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1729,Z5823,Z1729,Z1729⟩,⟨(R u117 Z2749 117),Z7082,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3861⟩,⟨⟨Z924,Z5328,Z924,Z924⟩,⟨Z1970,Z6202,Z1970,Z1970⟩,⟨(R u121 Z2930 121),(R Z7211 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4616,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1222 96),Z5508,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2318 u46 46),(R Z6789 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u64 Z3272 64),(R Z7513 u92 92),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5095 u112 112),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1485,Z5698,Z1485,Z1485⟩,⟨Z2611,Z6933,Z2611,Z2611⟩,⟨Z3708,(R Z7812 u46 46),Z3708,Z3708⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5225 u87 87) u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1818,(R Z5852 u112 112),Z1818,Z1818⟩,⟨(R u117 Z2781 117),Z7115,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3886⟩,⟨⟨(R u4 Z987 4),(R (R Z5375 u106 106) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2025 103),Z6340,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2946,(R Z7251 u94 94),Z2946,Z2946⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4382 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z5407,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2121 121),(R Z6526 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7310 u94 94),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4670 u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1282,Z5555,Z1282,Z1282⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6836 u92 92),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3458,Z7599,Z3458,Z3458⟩⟩,⟨⟨(R u4 Z563 4),Z5137,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1566,(R (R Z5773 u106 106) u112 112),Z1566,Z1566⟩,⟨(R u124 Z2701 124),(R Z6995 u94 94),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3775⟩,⟨⟨(R u15 Z765 15),(R (R Z5276 u87 87) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1864 68),Z6034,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7149,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z4184⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4482,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1103,Z5446,Z1103,Z1103⟩,⟨Z2207,Z6664,Z2207,Z2207⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z7400 u92 92),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4716,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1341,Z5577,Z1341,Z1341⟩,⟨(R u103 Z2444 103),(R Z6874 u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3548,(R (R Z7692 u92 92) u94 94),Z3548,Z3548⟩⟩,⟨⟨Z645,(R Z5177 u112 112),Z645,Z645⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5798 u112 112),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u53 Z2736 53),(R Z7057 u92 92),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3806⟩,⟨⟨Z895,(R Z5306 u87 87),Z895,Z895⟩,⟨(R Z1945 u46 46),Z6136,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2906 u128 128),Z7190,(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z4232 u87 87)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4570 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1141,Z5484,Z1141,Z1141⟩,⟨Z2238,(R Z6754 u94 94),Z2238,Z2238⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7475 u46 46),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z5076,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z5679,Z1393,Z1393⟩,⟨Z2560,Z6910,Z2560,Z2560⟩,⟨Z3595,(R (R Z7750 u46 46) u94 94),Z3595,Z3595⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R Z5204 u87 87),(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R Z1762 u106 106),Z5828,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2753,Z7087,Z2753,Z2753⟩,Z3874⟩,⟨⟨(R Z964 u87 87),(R Z5333 u112 112),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1974,(R Z6256 u94 94),Z1974,Z1974⟩,⟨(R u121 Z2934 121),Z7221,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4282⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4626,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1228 96),(R Z5525 u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2322,Z6800,Z2322,Z2322⟩,⟨Z3333,(R Z7525 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u15 Z506 15),Z5101,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1497 u94 94),Z5704,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2635,Z6937,Z2635,Z2635⟩,⟨Z3716,(R Z7849 u46 46),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z717 15),(R Z5229 u87 87),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1828 4),Z5858,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),(R Z7120 u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4126⟩,⟨⟨(R u68 Z1002 68),(R Z5380 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2029 103),(R Z6364 u94 94),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2954 57),Z7260,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4394 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5413,Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R Z6546 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3036 121),(R Z7339 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z295 15),Z4678,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1300,Z5562,Z1300,Z1300⟩,⟨Z2404,(R Z6843 u94 94),Z2404,Z2404⟩,⟨Z3489,(R Z7627 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z577 68),(R Z5155 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u15 Z1570 15),(R Z5779 u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u124 Z2710 124),Z7022,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3782⟩,⟨⟨(R u65 Z840 65),(R (R Z5285 u87 87) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1881 53),Z6050,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u64 Z2876 64),(R Z7163 u46 46),(R u64 Z2876 64),(R u64 Z2876 64)⟩,(R Z4194 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4494,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,Z5450,Z1115,Z1115⟩,⟨Z2216,Z6718,Z2216,Z2216⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7419 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4732,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1349,Z5583,Z1349,Z1349⟩,⟨(R u64 Z2462 64),Z6885,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3568,(R Z7700 u92 92),Z3568,Z3568⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5182,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),Z5805,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2740 117),Z7068,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3830⟩,⟨⟨Z903,Z5313,Z903,Z903⟩,⟨(R Z1950 u46 46),(R Z6154 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2911 u128 128),Z7196,(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4245 u87 87)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4585 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1155,(R Z5493 u112 112),Z1155,Z1155⟩,⟨Z2242,Z6764,Z2242,Z2242⟩,⟨Z3237,Z7492,Z3237,Z3237⟩⟩,⟨⟨(R u14 Z446 14),(R Z5081 u112 112),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5686,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2581,Z6917,Z2581,Z2581⟩,⟨Z3671,(R (R Z7759 u46 46) u94 94),Z3671,Z3671⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z5210 u87 87),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨Z1773,Z5837,Z1773,Z1773⟩,⟨(R u53 Z2757 53),Z7098,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3878⟩,⟨⟨(R Z969 u87 87),Z5338,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u103 Z2008 103),Z6298,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u121 Z2938 121),(R Z7228 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4636,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),Z5530,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,Z6809,Z2334,Z2334⟩,⟨Z3351,(R Z7535 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z535,Z5107,Z535,Z535⟩,⟨(R u14 Z1506 14),(R Z5759 u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2649,Z6946,Z2649,Z2649⟩,Z3722⟩,⟨⟨(R u15 Z722 15),(R (R Z5248 u87 87) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1836 4),Z5865,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2789 117),(R Z7129 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4136⟩,⟨⟨(R u68 Z1015 68),Z5389,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2055 u39 39),Z6392,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7279 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4402,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,(R Z5424 u112 112),Z1090,Z1090⟩,⟨(R Z2158 u46 46),(R Z6588 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z3040 121),(R Z7357 u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4692,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1313,(R Z5567 u112 112),Z1313,Z1313⟩,⟨(R u15 Z2411 15),Z6857,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3534,(R Z7647 u94 94),Z3534,Z3534⟩⟩,⟨⟨(R u68 Z590 68),Z5161,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1580 96),(R Z5785 u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u53 Z2724 53),Z7039,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3787⟩,⟨⟨(R u65 Z851 65),(R (R Z5294 u87 87) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6106,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2882,Z7175,Z2882,Z2882⟩,(R Z4206 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4509,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1124 u94 94),(R (R Z5466 u106 106) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2221,Z6733,Z2221,Z2221⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7441 u92 92),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z5061 u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1367,(R Z5668 u106 106),Z1367,Z1367⟩,⟨(R u64 Z2473 64),Z6898,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3582,(R Z7720 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u14 Z655 14),Z5188,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1718,(R Z5817 u112 112),Z1718,Z1718⟩,⟨(R u117 Z2744 117),Z7076,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3839⟩,⟨⟨Z914,Z5321,Z914,Z914⟩,⟨Z1964,Z6178,Z1964,Z1964⟩,⟨(R u57 Z2921 57),Z7202,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4594 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1203 u32 32),Z5499,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u124 Z2278 124),(R Z6775 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3259 u128 128),Z7507,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z464,Z5087,Z464,Z464⟩,⟨Z1471,(R Z5692 u112 112),Z1471,Z1471⟩,⟨Z2602,Z6923,Z2602,Z2602⟩,⟨Z3679,(R Z7783 u46 46),Z3679,Z3679⟩⟩,⟨⟨(R u15 Z709 15),(R Z5218 u87 87),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u103 Z1802 103),(R Z5845 u112 112),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2761 53),(R Z7107 u92 92),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3882⟩,⟨⟨(R u4 Z978 4),Z5359,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2014 103),Z6318,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u121 Z2942 121),(R Z7242 u92 92),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4309⟩⟩,⟨⟨⟨Z228,(R Z4650 u112 112),Z228,Z228⟩,⟨(R u121 Z1265 121),(R Z5545 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2345,Z6823,Z2345,Z2345⟩,⟨Z3357,(R Z7579 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z544 u79 79),Z5111,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u14 Z1510 14),(R Z5763 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2665,(R Z6960 u92 92),Z2665,Z2665⟩,Z3733⟩,⟨⟨(R u15 Z728 15),(R Z5254 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1851 68),Z5958,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2810 53),(R (R Z7133 u46 46) u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4162 u112 112)⟩,⟨⟨(R u53 Z1032 53),Z5395,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2066 103),Z6416,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2981 121),Z7294,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4368,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1043 53),(R Z5402 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2086 57),(R (R Z6494 u92 92) u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3013 57),Z7301,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z270,(R Z4660 u112 112),Z270,Z270⟩,⟨(R u121 Z1277 121),(R Z5552 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R Z6829 u92 92) u94 94),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3451,(R Z7591 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z557 4),(R Z5131 u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,(R (R Z5769 u106 106) u112 112),Z1553,Z1553⟩,⟨(R u124 Z2697 124),(R (R Z6988 u46 46) u92 92),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3741⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R Z5271 u87 87) u106 106),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u68 Z1860 68),(R Z5990 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2834 117),Z7142,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4172⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4418,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1100,Z5430,Z1100,Z1100⟩,⟨Z2196,Z6618,Z2196,Z2196⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z7388 u46 46),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4708,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1338 u92 92),Z5573,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u103 Z2438 103),Z6869,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3543,Z7679,Z3543,Z3543⟩⟩,⟨⟨(R u14 Z609 14),(R Z5172 u112 112),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1640 96),Z5794,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u53 Z2731 53),(R Z7049 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3801⟩,⟨⟨Z877,(R Z5302 u87 87),Z877,Z877⟩,⟨Z1924,(R Z6129 u94 94),Z1924,Z1924⟩,⟨Z2898,(R Z7184 u46 46),Z2898,Z2898⟩,(R (R Z4226 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4562 u106 106) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1134,Z5479,Z1134,Z1134⟩,⟨Z2233,(R Z6744 u46 46),Z2233,Z2233⟩,⟨(R Z3183 u46 46),(R Z7450 u94 94),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5072 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1390 u92 92),Z5674,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6906 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3591,(R Z7738 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z5198 u87 87) u106 106),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1744,Z5824,Z1744,Z1744⟩,⟨(R u117 Z2750 117),Z7083,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3866⟩,⟨⟨Z930,(R Z5330 u106 106),Z930,Z930⟩,⟨Z1971,(R Z6220 u46 46),Z1971,Z1971⟩,⟨(R u121 Z2931 121),(R Z7216 u92 92),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4260⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4620,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 Z1223 96),(R Z5522 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2319 u46 46),Z6790,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u64 Z3278 64),(R (R Z7518 u46 46) u92 92),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5096,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1487,Z5700,Z1487,Z1487⟩,⟨Z2613,Z6934,Z2613,Z2613⟩,⟨Z3710,(R Z7833 u46 46),Z3710,Z3710⟩⟩,⟨⟨(R u15 Z714 15),(R Z5226 u87 87),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1822 4),Z5853,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2782 117),Z7116,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3959⟩,⟨⟨(R u4 Z989 4),(R Z5376 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2026 103),Z6350,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2951 57),(R (R Z7253 u46 46) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4384 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),Z5408,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2123 121),(R Z6536 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7323,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4672 u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1288,Z5557,Z1288,Z1288⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6839 u94 94),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3462,Z7600,Z3462,Z3462⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5150 u106 106) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1567 15),(R Z5774 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u124 Z2703 124),(R (R Z6997 u46 46) u94 94),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3776⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z5278 u87 87) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7150,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4486 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R Z5447 u112 112),Z1105,Z1105⟩,⟨Z2210,(R Z6690 u46 46),Z2210,Z2210⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R Z7401 u94 94),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4718,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1344,Z5579,Z1344,Z1344⟩,⟨(R (R Z2450 u79 79) u112 112),Z6875,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3550,(R (R (R Z7693 u46 46) u92 92) u94 94),Z3550,Z3550⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5178,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5800 u112 112),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u117 Z2737 117),(R Z7058 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3808⟩,⟨⟨Z897,(R Z5308 u87 87),Z897,Z897⟩,⟨(R Z1946 u46 46),Z6138,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2907 u128 128),(R Z7191 u92 92),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z4234 u87 87)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4574 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1151,Z5486,Z1151,Z1151⟩,⟨Z2239,Z6755,Z2239,Z2239⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7479 u46 46),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5078 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1396,(R Z5680 u112 112),Z1396,Z1396⟩,⟨Z2572,Z6911,Z2572,Z2572⟩,⟨Z3596,(R Z7754 u94 94),Z3596,Z3596⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z5206 u87 87),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R Z1763 u106 106),Z5830,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2754 53),(R Z7091 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3875⟩,⟨⟨(R Z966 u87 87),Z5334,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1975,Z6262,Z1975,Z1975⟩,⟨(R u121 Z2935 121),Z7222,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4628,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1231 u87 87),Z5526,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2325,Z6801,Z2325,Z2325⟩,⟨Z3337,(R Z7526 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z512 15),Z5103,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1498 u94 94),Z5707,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2639,Z6940,Z2639,Z2639⟩,Z3718⟩,⟨⟨(R u15 Z718 15),(R Z5231 u87 87),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1831 4),Z5859,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2786 117),(R Z7123 u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4130⟩,⟨⟨(R u68 Z1006 68),(R Z5381 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,Z6366,Z2030,Z2030⟩,⟨(R u57 Z2955 57),(R Z7261 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4342 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4396 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5414,Z1082,Z1082⟩,⟨(R Z2131 u106 106),(R Z6548 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3037 121),(R (R Z7343 u92 92) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4686,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1302,Z5564,Z1302,Z1302⟩,⟨(R u15 Z2405 15),(R (R Z6844 u46 46) u94 94),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3527,(R (R Z7633 u92 92) u94 94),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z581 68),(R Z5156 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1571,(R Z5781 u106 106),Z1571,Z1571⟩,⟨Z2715,(R Z7031 u46 46),Z2715,Z2715⟩,Z3783⟩,⟨⟨(R u65 Z843 65),(R Z5288 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6062 u94 94),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u64 Z2877 64),Z7164,(R u64 Z2877 64),(R u64 Z2877 64)⟩,(R Z4196 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4498,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1118,Z5452,Z1118,Z1118⟩,⟨Z2217,Z6719,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7430 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z5057 u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1358,Z5586,Z1358,Z1358⟩,⟨(R u64 Z2464 64),Z6886,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3574,(R (R Z7701 u46 46) u92 92),Z3574,Z3574⟩⟩,⟨⟨(R Z651 u79 79),Z5183,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1700 65),Z5812,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2741 117),(R Z7071 u92 92),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3833⟩,⟨⟨Z908,(R Z5317 u106 106),Z908,Z908⟩,⟨Z1954,Z6162,Z1954,Z1954⟩,⟨(R u57 Z2914 57),Z7197,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4586 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,Z5494,Z1182,Z1182⟩,⟨Z2243,Z6766,Z2243,Z2243⟩,⟨Z3256,(R Z7501 u92 92),Z3256,Z3256⟩⟩,⟨⟨(R u14 Z452 14),Z5083,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1447,(R Z5687 u112 112),Z1447,Z1447⟩,⟨Z2582,Z6919,Z2582,Z2582⟩,⟨Z3674,(R Z7760 u94 94),Z3674,Z3674⟩⟩,⟨⟨(R u15 Z706 15),(R Z5214 u87 87),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1779,(R Z5839 u112 112),Z1779,Z1779⟩,⟨(R u53 Z2758 53),Z7099,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3879⟩,⟨⟨Z970,Z5339,Z970,Z970⟩,⟨(R u103 Z2009 103),(R Z6306 u92 92),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2939 121),Z7229,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4298⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4642,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1244 57),Z5531,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2336,Z6810,Z2336,Z2336⟩,⟨Z3352,(R Z7561 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R Z540 u79 79),(R Z5108 u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1507,(R Z5760 u106 106),Z1507,Z1507⟩,⟨Z2660,(R Z6949 u94 94),Z2660,Z2660⟩,Z3724⟩,⟨⟨(R u15 Z723 15),(R Z5250 u87 87),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1837 4),Z5868,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,(R Z7130 u94 94),Z2806,Z2806⟩,Z4142⟩,⟨⟨(R Z1018 u92 92),(R Z5390 u112 112),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u103 Z2057 103),Z6394,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7280,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4406,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,Z5425,Z1093,Z1093⟩,⟨(R Z2159 u46 46),Z6602,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3041 121),(R (R Z7358 u46 46) u94 94),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4694,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1314,(R Z5568 u112 112),Z1314,Z1314⟩,⟨Z2413,(R Z6859 u46 46),Z2413,Z2413⟩,⟨Z3536,(R (R Z7648 u46 46) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R Z595 u92 92),Z5164,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 Z1583 96),(R Z5788 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u53 Z2725 53),Z7040,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3789⟩,⟨⟨(R u65 Z854 65),(R (R Z5296 u87 87) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6110,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2891,Z7176,Z2891,Z2891⟩,(R (R Z4214 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4510,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1125,(R Z5469 u106 106),Z1125,Z1125⟩,⟨Z2222,Z6734,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7444 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5063 u87 87) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R Z5670 u106 106),Z1378,Z1378⟩,⟨(R u64 Z2474 64),Z6901,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3583,(R (R Z7723 u46 46) u92 92),Z3583,Z3583⟩⟩,⟨⟨(R u14 Z657 14),Z5189,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1720,(R Z5819 u112 112),Z1720,Z1720⟩,⟨(R u117 Z2745 117),Z7077,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3840⟩,⟨⟨Z915,Z5323,Z915,Z915⟩,⟨Z1965,Z6180,Z1965,Z1965⟩,⟨(R u57 Z2922 57),(R Z7204 u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4596 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1207 u32 32),Z5501,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6780,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3260 u128 128),(R Z7508 u46 46),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z5088,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1472,Z5693,Z1472,Z1472⟩,⟨Z2607,Z6926,Z2607,Z2607⟩,⟨Z3691,(R Z7791 u46 46),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z710 15),(R Z5220 u87 87),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z1803 103),(R Z5846 u112 112),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2762 53),(R Z7108 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3883⟩,⟨⟨(R u4 Z982 4),Z5361,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2020 103),Z6331,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u121 Z2943 121),(R (R Z7244 u46 46) u92 92),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4310⟩⟩,⟨⟨⟨(R u14 Z242 14),(R Z4652 u112 112),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u121 Z1268 121),(R Z5546 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2346,Z6824,Z2346,Z2346⟩,⟨Z3359,(R Z7582 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z545 u79 79),Z5113,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u14 Z1517 14),(R Z5764 u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2666,(R Z6972 u94 94),Z2666,Z2666⟩,Z3735⟩,⟨⟨(R u15 Z729 15),(R Z5256 u87 87),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1853 68),Z5966,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),(R Z7134 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4163 u112 112)⟩,⟨⟨(R u53 Z1036 53),(R Z5397 u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2068,(R Z6436 u46 46),Z2068,Z2068⟩,⟨Z2999,Z7295,Z2999,Z2999⟩,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4374,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),Z5404,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2089 57),(R (R Z6496 u92 92) u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3014 57),(R Z7303 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4666 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1279 121),Z5553,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6830 u92 92),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3454,(R (R Z7593 u46 46) u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u4 Z560 4),Z5134,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1564,(R (R Z5770 u106 106) u112 112),Z1564,Z1564⟩,⟨Z2698,(R Z6989 u92 92),Z2698,Z2698⟩,Z3756⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R Z5273 u87 87) u106 106),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u68 Z1862 68),Z5998,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7145,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z4174⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4420,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1101,(R Z5444 u106 106),Z1101,Z1101⟩,⟨Z2198,(R Z6640 u46 46),Z2198,Z2198⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z7392 u46 46),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4713,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1339 u94 94),Z5575,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2439,(R Z6870 u46 46),Z2439,Z2439⟩,⟨Z3546,(R Z7683 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z615 15),(R Z5174 u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z5795,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨(R u53 Z2732 53),Z7050,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3803⟩,⟨⟨Z882,(R Z5303 u87 87),Z882,Z882⟩,⟨Z1931,(R Z6130 u94 94),Z1931,Z1931⟩,⟨Z2901,Z7185,Z2901,Z2901⟩,(R (R Z4228 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4564 u106 106) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,(R Z5481 u112 112),Z1135,Z1135⟩,⟨Z2236,Z6745,Z2236,Z2236⟩,⟨(R Z3205 u128 128),(R Z7457 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z5073,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1391 u92 92),Z5676,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6907 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3593,(R Z7742 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z5201 u87 87) u112 112),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1760 u106 106),Z5826,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2751 117),(R Z7085 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3868⟩,⟨⟨Z935,Z5331,Z935,Z935⟩,⟨Z1972,Z6234,Z1972,Z1972⟩,⟨(R u121 Z2932 121),(R Z7217 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4622 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1224,Z5523,Z1224,Z1224⟩,⟨(R Z2320 u46 46),Z6793,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3317,(R Z7519 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z493,Z5098,Z493,Z493⟩,⟨(R Z1495 u94 94),Z5701,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2623,(R Z6935 u92 92),Z2623,Z2623⟩,⟨Z3712,(R Z7838 u46 46),Z3712,Z3712⟩⟩,⟨⟨(R u15 Z715 15),(R Z5227 u87 87),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1825 4),Z5855,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2783 117),(R (R Z7118 u92 92) u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R Z4122 u87 87)⟩,⟨⟨(R u4 Z990 4),(R Z5377 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2027 103),(R Z6358 u92 92),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2952 57),(R Z7254 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4330 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),Z5410,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2125 121),(R Z6538 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7333 u94 94),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z281,Z4674,Z281,Z281⟩,⟨Z1293,(R Z5559 u112 112),Z1293,Z1293⟩,⟨Z2401,(R Z6840 u94 94),Z2401,Z2401⟩,⟨Z3465,(R Z7601 u46 46),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z566 4),(R Z5152 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1568,(R Z5775 u106 106),Z1568,Z1568⟩,⟨(R u124 Z2707 124),(R Z6998 u94 94),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3778⟩,⟨⟨(R u1 Z814 1),(R Z5281 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1877 53),Z6042,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2859,(R Z7159 u46 46),Z2859,Z2859⟩,Z4188⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4488 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,Z5448,Z1108,Z1108⟩,⟨Z2212,(R Z6692 u46 46),Z2212,Z2212⟩,⟨Z3105,(R Z7412 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z367 68),Z4720,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1346,Z5580,Z1346,Z1346⟩,⟨Z2459,(R Z6878 u46 46),Z2459,Z2459⟩,⟨Z3563,(R (R Z7694 u92 92) u94 94),Z3563,Z3563⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5179,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z5801 u112 112),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨(R u117 Z2738 117),Z7062,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3823⟩,⟨⟨Z899,(R Z5309 u87 87),Z899,Z899⟩,⟨(R Z1948 u46 46),Z6140,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2909 u128 128),(R Z7192 u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4238 u87 87)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4576 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1153,(R Z5490 u112 112),Z1153,Z1153⟩,⟨Z2240,(R Z6760 u46 46),Z2240,Z2240⟩,⟨Z3211,(R Z7483 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z436,Z5079,Z436,Z436⟩,⟨(R Z1415 u32 32),Z5681,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2573,(R Z6913 u46 46),Z2573,Z2573⟩,⟨Z3613,(R (R Z7755 u46 46) u94 94),Z3613,Z3613⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z5207 u87 87),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R Z1764 u106 106),Z5833,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2755 53),(R Z7096 u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3876⟩,⟨⟨Z967,Z5335,Z967,Z967⟩,⟨Z1976,(R Z6278 u46 46),Z1976,Z1976⟩,⟨(R u121 Z2936 121),(R Z7223 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4632,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,Z5527,Z1235,Z1235⟩,⟨Z2328,Z6803,Z2328,Z2328⟩,⟨Z3339,(R (R Z7527 u46 46) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z523,(R Z5105 u106 106),Z523,Z523⟩,⟨Z1499,(R (R Z5754 u106 106) u112 112),Z1499,Z1499⟩,⟨Z2645,(R Z6942 u46 46),Z2645,Z2645⟩,Z3719⟩,⟨⟨(R u15 Z719 15),(R Z5233 u87 87),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1833 4),Z5862,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2787 117),(R (R Z7124 u46 46) u92 92),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z4132⟩,⟨⟨(R u68 Z1008 68),(R Z5383 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2044,Z6370,Z2044,Z2044⟩,⟨(R u57 Z2956 57),(R Z7268 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4344 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4398,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,Z5417,Z1087,Z1087⟩,⟨Z2151,(R (R Z6554 u46 46) u94 94),Z2151,Z2151⟩,⟨(R u121 Z3038 121),(R Z7344 u92 92),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z334,Z4688,Z334,Z334⟩,⟨Z1305,Z5565,Z1305,Z1305⟩,⟨Z2407,(R Z6845 u94 94),Z2407,Z2407⟩,⟨Z3530,(R (R Z7639 u46 46) u92 92),Z3530,Z3530⟩⟩,⟨⟨(R u68 Z583 68),(R Z5158 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u15 Z1572 15),(R Z5782 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u53 Z2721 53),Z7037,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3784⟩,⟨⟨(R u65 Z845 65),(R Z5290 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1905 117),Z6068,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2878,(R Z7167 u46 46),Z2878,Z2878⟩,(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4506,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1121,Z5453,Z1121,Z1121⟩,⟨Z2219,(R Z6727 u46 46),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7434 u92 92) u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z5058 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1363,(R (R Z5665 u106 106) u112 112),Z1363,Z1363⟩,⟨(R u64 Z2471 64),(R Z6891 u94 94),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3575,(R (R Z7708 u46 46) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u14 Z653 14),Z5185,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1706,Z5813,Z1706,Z1706⟩,⟨(R u117 Z2742 117),(R Z7072 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3835⟩,⟨⟨Z911,Z5319,Z911,Z911⟩,⟨Z1959,Z6170,Z1959,Z1959⟩,⟨(R u57 Z2917 57),(R Z7198 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4247 u87 87)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4587 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1185,Z5495,Z1185,Z1185⟩,⟨(R Z2267 u60 60),(R Z6768 u92 92),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3257,(R Z7502 u94 94),Z3257,Z3257⟩⟩,⟨⟨Z456,Z5084,Z456,Z456⟩,⟨Z1469,(R Z5688 u112 112),Z1469,Z1469⟩,⟨Z2585,Z6920,Z2585,Z2585⟩,⟨Z3675,(R (R Z7763 u46 46) u94 94),Z3675,Z3675⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5215 u87 87) u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z1796 103),(R Z5842 u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2759 53),(R Z7103 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3880⟩,⟨⟨(R u4 Z973 4),(R Z5356 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2011 103),(R Z6310 u94 94),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u121 Z2940 121),(R Z7234 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4644,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1245 57),(R Z5543 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2342,(R Z6819 u94 94),Z2342,Z2342⟩,⟨Z3353,(R Z7568 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R Z541 u79 79),Z5109,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u14 Z1508 14),(R (R Z5761 u106 106) u112 112),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2661,Z6950,Z2661,Z2661⟩,Z3727⟩,⟨⟨(R u15 Z724 15),(R (R Z5251 u87 87) u112 112),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1838 4),Z5871,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2807 53),(R Z7131 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4150 u106 106)⟩,⟨⟨Z1023,Z5392,Z1023,Z1023⟩,⟨(R u103 Z2059 103),(R Z6410 u94 94),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2977 121),(R Z7283 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4353⟩⟩⟩,⟨⟨⟨⟨Z35,Z4408,Z35,Z35⟩,⟨Z1097,Z5426,Z1097,Z1097⟩,⟨(R Z2161 u46 46),Z6610,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3086 124),(R Z7359 u94 94),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z346 4),Z4702,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z5570 u112 112),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R u15 Z2414 15),Z6860,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3538,(R Z7649 u94 94),Z3538,Z3538⟩⟩,⟨⟨Z599,Z5166,Z599,Z599⟩,⟨(R u96 Z1586 96),(R Z5789 u112 112),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u53 Z2726 53),(R Z7042 u92 92),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3792⟩,⟨⟨Z859,(R (R Z5297 u87 87) u112 112),Z859,Z859⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6114,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2892,(R Z7178 u94 94),Z2892,Z2892⟩,(R Z4218 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4511,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1126 u94 94),(R Z5471 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2223,(R Z6737 u92 92),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7447 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5065 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,(R Z5671 u106 106),Z1379,Z1379⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6902,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3585,(R Z7724 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u14 Z658 14),Z5192,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1724,(R Z5821 u112 112),Z1724,Z1724⟩,⟨(R u117 Z2747 117),(R Z7078 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3841⟩,⟨⟨Z916,Z5325,Z916,Z916⟩,⟨Z1966,Z6182,Z1966,Z1966⟩,⟨(R u57 Z2928 57),(R Z7205 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4254⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4606,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1208 u32 32),Z5504,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2295,(R Z6783 u94 94),Z2295,Z2295⟩,⟨(R u64 Z3266 64),Z7509,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5090,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1473,Z5694,Z1473,Z1473⟩,⟨Z2608,(R Z6928 u46 46),Z2608,Z2608⟩,⟨Z3692,(R Z7792 u46 46),Z3692,Z3692⟩⟩,⟨⟨(R u15 Z711 15),(R Z5221 u87 87),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u103 Z1808 103),(R Z5848 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2763 53),Z7112,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3884⟩,⟨⟨(R u4 Z984 4),Z5362,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2021 103),(R Z6334 u46 46),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2944 121),(R Z7245 u92 92),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4311⟩⟩,⟨⟨⟨(R u14 Z243 14),(R Z4654 u112 112),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u121 Z1270 121),(R Z5547 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2347,(R Z6825 u46 46),Z2347,Z2347⟩,⟨Z3373,(R (R Z7584 u46 46) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z546,Z5114,Z546,Z546⟩,⟨Z1518,(R Z5766 u106 106),Z1518,Z1518⟩,⟨Z2667,Z6973,Z2667,Z2667⟩,Z3737⟩,⟨⟨(R u15 Z730 15),(R Z5257 u87 87),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u68 Z1854 68),Z5970,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2819 53),Z7137,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4164 u112 112)⟩,⟨⟨(R u53 Z1038 53),(R Z5398 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2072,(R Z6454 u94 94),Z2072,Z2072⟩,⟨(R u57 Z3010 57),(R Z7296 u92 92),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4362⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25284 ok25284)
