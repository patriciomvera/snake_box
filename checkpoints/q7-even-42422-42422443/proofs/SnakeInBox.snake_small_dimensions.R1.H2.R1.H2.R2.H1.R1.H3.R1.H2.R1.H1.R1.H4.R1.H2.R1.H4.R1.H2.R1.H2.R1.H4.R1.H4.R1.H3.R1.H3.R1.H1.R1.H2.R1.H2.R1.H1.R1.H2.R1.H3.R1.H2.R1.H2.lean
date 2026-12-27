import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33733 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539303) (lf 96767089967126) (lf 90117)) (node (lf 11879653543) (lf 1135039056419192944) (lf 11879653543) (lf 11879653543)) (node (lf 62127843434573) (lf 9371981919621785370682) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 1022424879364341808) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812062219) (lf 123155906617440) (lf 936852087324147744) (lf 1812062219)) (node (lf 12550824083) (lf 123155906297940) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 9371954909019137376334) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564565) (lf 8117234002149041668108) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161207443) (lf 918836587491065914) (lf 107763280150566) (lf 14161207443)) (node (lf 12819341497) (lf 9150512897748741242926) (lf 12819341497) (lf 12819341497)) (node (lf 17114603679) (lf 1135030259721994336) (lf 17114603679) (lf 17114603679)) (node (lf 17114783935) (lf 7969660050658608447502) (lf 17114783935) (lf 17114783935))) (node (node (lf 88521357615255) (lf 131950321729620) (lf 108864805060676) (lf 88521357615255)) (node (lf 15638012101) (lf 123152013983798) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 124807187431444) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440955) (lf 7969714097152671875092) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3482023) (lf 127553416003606) (lf 1204363)) (node (lf 12550758563) (lf 95668115636270) (lf 12550758563) (lf 12550758563)) (node (lf 132505178579145) (lf 1035940071327039564) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 124807321976894) (lf 1974385) (lf 1974385))) (node (node (lf 112159649513604) (lf 95666437537838) (lf 120957017227296) (lf 112159649513604)) (node (lf 34638307581975) (lf 1080987066475348064) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 117654455763028) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114800375) (lf 7010483400919983849484) (lf 17114800375) (lf 17114800375))) (node (node (lf 7895918115861830975622) (lf 1135009369000722437) (lf 114361021104176) (lf 7895918115861830975622)) (node (lf 1597507) (lf 9371954891426951331886) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 1144046255204073572) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 7969714093854136991758) (lf 3162383) (lf 3162383))) (node (node (lf 6509830169) (lf 1035945568885194757) (lf 6509830169) (lf 6509830169)) (node (lf 51132727140421) (lf 1144046255204073526) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117024664621465768) (lf 1022418280549646358) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3260743) (lf 7010555462912068419604) (lf 3260743) (lf 3260743)))) (node (node (node (lf 122887) (lf 3187075) (lf 8117360110635189665818) (lf 122887)) (node (lf 91277957880799342247591950) (lf 138549069316150) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430134419) (lf 9371954907919625748556) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367650955440) (lf 1044959921408114758) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1187857) (lf 1135002772535476270) (lf 855787294299766820) (lf 1187857)) (node (lf 11585104751532957909018) (lf 1135043456143425656) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1117015867454455960) (lf 1080990361923141716) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641238713) (lf 7231916387398939181068) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805780631) (lf 1080976068271767557) (lf 118759604551736) (lf 10805780631)) (node (lf 112163408068740) (lf 1080966172666970166) (lf 112163408068740) (lf 112163408068740)) (node (lf 1013430876934635680) (lf 1022407284762116108) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162407) (lf 96766553096206) (lf 3162407) (lf 3162407))) (node (node (lf 8338730055520019054755) (lf 1117015860944044039) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301325) (lf 8486430117691059191866) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 15234973722) (lf 1958125) (lf 1958125)) (node (lf 3391829) (lf 1044938477575929876) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1187973) (lf 8925921287) (lf 120956614574106) (lf 1187973)) (node (lf 1450033) (lf 112160790052940) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1008919572671791182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007219) (lf 6124958620587021942796) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 123151745204231) (lf 96768163708966) (lf 11879456909)) (node (lf 34638576148527) (lf 8486340039101441851438) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369941) (lf 1035945568885309526) (lf 8389369941) (lf 8389369941)) (node (lf 1711436586065690716) (lf 7969849200743446724620) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12550660251) (lf 1117005966212005966) (lf 7674728344649111994430) (lf 12550660251)) (node (lf 4899528773) (lf 1135020364117164086) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 1022418280012775438) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375413) (lf 6789077440436839301140) (lf 3375413) (lf 3375413))) (node (node (lf 8486285992611741450374) (lf 138547391594596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920481182758551622) (lf 8855401027962940342330) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389501029) (lf 124807187562532) (lf 8389501029) (lf 8389501029)) (node (lf 3408225) (lf 118757188632596) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 855787293360242710) (lf 548875)) (node (lf 12416524453) (lf 1144050653720461432) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192777) (lf 9372080998813587701818) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449731119) (lf 936845487771353136) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 126454441230341) (lf 8117423164328507850784) (lf 11476770955)) (node (lf 3422855189) (lf 136350046027860) (lf 3422855189) (lf 3422855189)) (node (lf 14430036119) (lf 1144027563506303054) (lf 14430036119) (lf 14430036119)) (node (lf 16913465589) (lf 7010438364923710062604) (lf 16913465589) (lf 16913465589))) (node (node (lf 1220629) (lf 102263641767994) (lf 118758396592166) (lf 1220629)) (node (lf 12819308705) (lf 1035923578652622894) (lf 12819308705) (lf 12819308705)) (node (lf 2089167) (lf 9298194964217533874272) (lf 2089167) (lf 2089167)) (node (lf 3195139) (lf 5903633721598635327502) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282391) (lf 136348368306260) (lf 127556503011396) (lf 105014166282391)) (node (lf 5302231115) (lf 1135030259721961526) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 1022431474555158548) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162431) (lf 7010501419716539875348) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597587) (lf 3391859) (lf 7010483408616565243930) (lf 1597587)) (node (lf 3288637453) (lf 1135002774213197870) (lf 3288637453) (lf 3288637453)) (node (lf 132506252353737) (lf 1144026463994544204) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992432) (lf 127558584074344) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961593089371192508422) (lf 927837189676056622) (lf 7010510435711887654948) (lf 9961593089371192508422)) (node (lf 1515577) (lf 126454441230436) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 1144031961552699476) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783959) (lf 6125057699778824273932) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 1144016568860000314) (lf 855787295641944120) (lf 1253401)) (node (lf 14161584323) (lf 9298194936729743179822) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401054597152) (lf 9372026979807314968678) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162391) (lf 7674584203072756809742) (lf 3162391) (lf 3162391))) (node (node (lf 10805829777) (lf 1080981567373705302) (lf 10805829777) (lf 10805829777)) (node (lf 59928551661581) (lf 918836584202731578) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621220008) (lf 1044959918186889238) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3440973) (lf 8117360107336654782484) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1171591) (lf 3416479) (lf 936852086921494554) (lf 1171591)) (node (lf 105015240155303) (lf 102265185271866) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933972369429) (lf 1135019264605716556) (lf 48933972369429) (lf 48933972369429)) (node (lf 958547) (lf 1044959922079203408) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 102263641554998) (lf 7674701308757696561188) (lf 5435957263)) (node (lf 103916399648939) (lf 918829986595913774) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728667) (lf 1117024657037197396) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933496) (lf 96766418878476) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416393365) (lf 1117004866834595916) (lf 12752224318) (lf 12416393365)) (node (lf 98530627489893313900199942) (lf 112155823800374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 1022425976460066828) (lf 1892579) (lf 1892579)) (node (lf 3375405) (lf 1044938477173276686) (lf 3375405) (lf 3375405))) (node (node (lf 827429) (lf 1144037459580928096) (lf 827429) (lf 827429)) (node (lf 130305886822541) (lf 9371873833230728282170) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958115) (lf 1022418281220735008) (lf 1958115) (lf 1958115)) (node (lf 3539285) (lf 8117423157731438084116) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1253521) (lf 10603642887) (lf 7010501426313609642016) (lf 1253521)) (node (lf 11879702697) (lf 1135019266887614540) (lf 11879702697) (lf 11879702697)) (node (lf 48934106587159) (lf 1144027563506171982) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859795) (lf 7969633027961332547596) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 126452763508790) (lf 7674674288259443916838) (lf 14027202705)) (node (lf 1432179320012849198) (lf 918829987132964910) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 16980353229) (lf 8855473100950141190230) (lf 16980353229) (lf 16980353229)) (node (lf 139104127525053) (lf 107761535320076) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214813717) (lf 1144027564110495822) (lf 7969885257028256448574) (lf 2214813717)) (node (lf 5436416069) (lf 6711574582) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 1044959917650018318) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506485) (lf 6789095454835348815892) (lf 3506485) (lf 3506485))) (node (node (lf 1384489) (lf 139647037456484) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 1008908577824047162) (lf 114912858300559) (lf 114912858300559)) (node (lf 1024109) (lf 15235055652) (lf 1024109) (lf 1024109)) (node (lf 3514795) (lf 7010456384819777716246) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 104463671476246) (lf 1138821)) (node (lf 15637881001) (lf 1144052852877934716) (lf 15637881001) (lf 15637881001)) (node (lf 101553901350691461298454544) (lf 927853680135880780) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194287) (lf 124807187726392) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 131951999639664) (lf 7674737335355692335136) (lf 13624270987)) (node (lf 1387172460663029780) (lf 117658348191830) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 53332287348821) (lf 9371981930616901648462) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 846761401736445964) (lf 8121147479) (lf 8121147479))) (node (node (lf 10000416900) (lf 102261292744709) (lf 101166881374256) (lf 10000416900)) (node (lf 12685025441) (lf 8265105211006091182126) (lf 12685025441) (lf 12685025441)) (node (lf 14430101663) (lf 9372026976508780085344) (lf 14430101663) (lf 14430101663)) (node (lf 3514795) (lf 6125012664882062114830) (lf 3514795) (lf 3514795))) (node (node (lf 105014032031895) (lf 138547391594580) (lf 118760544075846) (lf 105014032031895)) (node (lf 13758980235) (lf 136347495727158) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 1022438071625023508) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 90169885884436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3539315) (lf 6125057707475405668378) (lf 106501)) (node (lf 1351139264657915916) (lf 113260301500470) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 8855378520966094717072) (lf 8855401037858544992332) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507191877809) (lf 1044959920871243838) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 96217938927759) (lf 95664222879749) (lf 91270471270436) (lf 96217938927759)) (node (lf 8120639529) (lf 139648580960356) (lf 8120639529) (lf 8120639529)) (node (lf 136903762043033) (lf 1117015860944044116) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164312) (lf 7674584201973245181964) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893719) (lf 112159112200268) (lf 7969849224932702535736) (lf 5972893719)) (node (lf 1613893) (lf 9372080992216517935150) (lf 1613893) (lf 1613893)) (node (lf 15101304993) (lf 9372063014101892137072) (lf 15101304993) (lf 15101304993)) (node (lf 3326231) (lf 7010510423617259749390) (lf 3326231) (lf 3326231))) (node (node (lf 1008894837821472912) (lf 1135024762768031830) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344827939107644646129676) (lf 8486421110491804434490) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893003) (lf 1022413882771505178) (lf 893003) (lf 893003)) (node (lf 3408207) (lf 7969822183543728963604) (lf 3408207) (lf 3408207)))) (node (node (node (lf 204817) (lf 3539325) (lf 12617728026) (lf 204817)) (node (lf 105015105904807) (lf 1080966175754420282) (lf 105015105904807) (lf 105015105904807)) (node (lf 64327672078421) (lf 9298194953222417596492) (lf 64327672078421) (lf 64327672078421)) (node (lf 974899) (lf 1044959922616074328) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 5637586949) (lf 107763145932836) (lf 3288604689)) (node (lf 855787295844221098) (lf 1116988373153005614) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332555767885) (lf 1144050653250650196) (lf 53332555767885) (lf 53332555767885)) (node (lf 1121530463204868280) (lf 8117396131735627300876) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14564139161) (lf 963883579015348302) (lf 990900782289879110) (lf 14564139161)) (node (lf 127008023060679) (lf 1035940071326974006) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280644) (lf 1044959917515800588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522861) (lf 104463134605326) (lf 3522861) (lf 3522861))) (node (node (lf 11275640964) (lf 126452897726564) (lf 11275640964) (lf 11275640964)) (node (lf 8707800064226900869260) (lf 1035930175722389562) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859755) (lf 1022431475360464928) (lf 1859755) (lf 1859755)) (node (lf 3473751) (lf 8560172037099036901396) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646745) (lf 112160790339660) (lf 7969741125347505913888) (lf 1646745)) (node (lf 16174686353) (lf 1008919576832639054) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713788950) (lf 8855401038958056620110) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 138546787041285) (lf 855787294433984550) (lf 1812111379)) (node (lf 17114325179) (lf 8486421103894734667822) (lf 17114325179) (lf 17114325179)) (node (lf 1843407) (lf 9298239994716249522262) (lf 1843407) (lf 1843407)) (node (lf 139104060407996) (lf 114358605185036) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 6241345557) (lf 123154362794068) (lf 8560226103384309628990) (lf 6241345557)) (node (lf 7047094345) (lf 139646433132598) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 720657310883774484) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473719) (lf 7969687075554907602964) (lf 3473719) (lf 3473719))) (node (node (lf 7046766631) (lf 1117019160351539302) (lf 7046766631) (lf 7046766631)) (node (lf 14027448463) (lf 9298167921729048674362) (lf 14027448463) (lf 14027448463)) (node (lf 16980484301) (lf 1022424878693253158) (lf 16980484301) (lf 16980484301)) (node (lf 3457381) (lf 7010483406417541988374) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 8117504223624242528278) (lf 1138823)) (node (lf 3959808043) (lf 927837191353778222) (lf 3959808043) (lf 3959808043)) (node (lf 132506252353743) (lf 9371873843126332932172) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718415) (lf 1022425979412856888) (lf 17114718415) (lf 17114718415))) (node (node (lf 5167521805) (lf 138549069389948) (lf 8117504229121800667168) (lf 5167521805)) (node (lf 31339772796951) (lf 1135024764445753430) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769431) (lf 9298276019115222040654) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 84671790792716) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777027746147745798) (lf 1080966174076698682) (lf 104465416306736) (lf 10256777027746147745798)) (node (lf 104466222612640) (lf 1008901980754280494) (lf 104466222612640) (lf 104466222612640)) (node (lf 1843297) (lf 1080990361923141732) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 84671925010446) (lf 3227913) (lf 3227913))) (node (node (lf 10671546511) (lf 139647037456468) (lf 120960238452816) (lf 10671546511)) (node (lf 1679437) (lf 1117019159478976566) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 1022405086409916438) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293509) (lf 8117315071340380995604) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 3424633) (lf 7969741122048971030554) (lf 1155205)) (node (lf 26941189316623) (lf 10604019766) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 1008918473428697164) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 15235317828) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7600770206283894702214) (lf 1035923578652311559) (lf 96768029491236) (lf 7600770206283894702214)) (node (lf 16711622809) (lf 1144040759793533030) (lf 16711622809) (lf 16711622809)) (node (lf 1008925627905540248) (lf 131948912345172) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905775456473) (lf 7674593209172499939340) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3825475609) (lf 112159246549068) (lf 7969876246530466807864) (lf 3825475609)) (node (lf 97926681079912863791333380) (lf 963872580610506806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 1022398488668962828) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490077) (lf 7674638246268285353998) (lf 3490077) (lf 3490077))) (node (node (lf 12013838499) (lf 1035951066443415557) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 927843783457488954) (lf 121509793849485) (lf 121509793849485)) (node (lf 909355) (lf 1022431474957811738) (lf 909355) (lf 909355)) (node (lf 3244369) (lf 882808890990297108) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187975) (lf 3441023) (lf 8117504225823265783834) (lf 1187975)) (node (lf 8781442908838841073806) (lf 927853684028194892) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132995510293) (lf 9298276018015710412876) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 14764761180) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 117656670355510) (lf 120957285662756) (lf 10805715087)) (node (lf 855786745484361882) (lf 837765193840148526) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321741) (lf 8855446079352376918102) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 990895281510514700) (lf 2072701) (lf 2072701))) (node (node (lf 3959644171) (lf 113258623959118) (lf 990910677894529112) (lf 3959644171)) (node (lf 8486466154191170060422) (lf 963883575726948406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 1022405085873045518) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 118756785979406) (lf 3178801) (lf 3178801))) (node (node (lf 88859811084653856798556166) (lf 136347495727109) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1144016568389894202) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 15235022880) (lf 7584194661) (lf 7584194661)) (node (lf 3227993) (lf 7969930269934786052116) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1006739467) (lf 10604306516) (lf 8117360113933724549152) (lf 1006739467)) (node (lf 483379) (lf 1117005967889727566) (lf 483379) (lf 483379)) (node (lf 119311441748167) (lf 1008919572940324942) (lf 119311441748167) (lf 119311441748167)) (node (lf 991349) (lf 7010429357724455305228) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 139646903238710) (lf 7969849215037097885734) (lf 12013707411)) (node (lf 105015911243935) (lf 927837186387722286) (lf 105015911243935) (lf 105015911243935)) (node (lf 17114603735) (lf 9372081014206750490710) (lf 17114603735) (lf 17114603735)) (node (lf 14093884496544902529086) (lf 127552744914956) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6241394701) (lf 9060515924) (lf 120959030493246) (lf 6241394701)) (node (lf 14564270279) (lf 1080981565829988406) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498665) (lf 792714904921833492) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277113) (lf 6789122476433113088020) (lf 3277113) (lf 3277113))) (node (node (lf 3825606697) (lf 1144040757645852677) (lf 3825606697) (lf 3825606697)) (node (lf 16040714383) (lf 1144016568390025274) (lf 16040714383) (lf 16040714383)) (node (lf 8523751535) (lf 1044959919260631078) (lf 8523751535) (lf 8523751535)) (node (lf 3408231) (lf 846766899965755414) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 846777895082197014) (lf 90119)) (node (lf 12416524455) (lf 1144046255204073477) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434569) (lf 9298239979323086733370) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 1022425978875985968) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033287691) (lf 10604019717) (lf 990895282852692000) (lf 5033287691)) (node (lf 102266595197074) (lf 10604019796) (lf 102266595197074) (lf 102266595197074)) (node (lf 14430134471) (lf 1035941170838798414) (lf 14430134471) (lf 14430134471)) (node (lf 958565) (lf 81373255860236) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 927843786745823290) (lf 7969885243834116915238) (lf 12013756563)) (node (lf 12819341489) (lf 9298086850338686091310) (lf 12819341489) (lf 12819341489)) (node (lf 1761487) (lf 1144037459110953056) (lf 1761487) (lf 1761487)) (node (lf 17114718399) (lf 8117234003248553295886) (lf 17114718399) (lf 17114718399))) (node (node (lf 88521357615247) (lf 131948912214023) (lf 8117504248913009967172) (lf 88521357615247)) (node (lf 14564335817) (lf 1035951066443415606) (lf 14564335817) (lf 14564335817)) (node (lf 62129454227529) (lf 103364026130452) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473723) (lf 87970862596116) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3506545) (lf 6493974574551758274586) (lf 1335435)) (node (lf 12550758539) (lf 1035923582410866734) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353741) (lf 1080976068271833164) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 124807858847814) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112159850864772) (lf 837765192095219717) (lf 127554087092256) (lf 112159850864772)) (node (lf 93696104730989123407855654) (lf 1117015863494377568) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769417) (lf 1080981565829988436) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130791) (lf 7674566187574735667212) (lf 16712130791) (lf 16712130791))) (node (node (lf 963853893275631750) (lf 1135009369605242938) (lf 118759067680816) (lf 963853893275631750)) (node (lf 4765294659) (lf 1135002771931299886) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098192) (lf 1144050653250650212) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244303) (lf 87970459942926) (lf 3244303) (lf 3244303))) (node (node (lf 6509830161) (lf 1035945570965700694) (lf 6509830161) (lf 6509830161)) (node (lf 44535388872717) (lf 1144050653250650166) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110232232) (lf 124807187447830) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3342663) (lf 7305703368091958116372) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 3219847) (lf 96767358402586) (lf 188423)) (node (lf 91277957943849737030778894) (lf 139648580960310) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728707) (lf 1035940071327170636) (lf 1728707) (lf 1728707)) (node (lf 1085497268139327664) (lf 15235334214) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1140973581) (lf 1144009971790233646) (lf 936852087592583204) (lf 1140973581)) (node (lf 11585104749883086422042) (lf 1144050655398183032) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810643) (lf 1117019159478976596) (lf 1810643) (lf 1810643)) (node (lf 136905641107641) (lf 7674638245168773726220) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416393367) (lf 1080976069681348684) (lf 120958627840056) (lf 12416393367)) (node (lf 112163609419908) (lf 1116994970222805046) (lf 112163609419908) (lf 112163609419908)) (node (lf 827491) (lf 1022408384273760268) (lf 827491) (lf 827491)) (node (lf 3227943) (lf 8560117990604973473806) (lf 3227943) (lf 3227943))) (node (node (lf 303139) (lf 1135030259721961477) (lf 303139) (lf 303139)) (node (lf 130306155323533) (lf 8855364999165921312826) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941731) (lf 1022407286104293408) (lf 1941731) (lf 1941731)) (node (lf 3424597) (lf 12617678868) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253509) (lf 95668115906606) (lf 127553684439066) (lf 1253509)) (node (lf 7583703087) (lf 1035940075085283404) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726248130400518164) (lf 1080977167783460942) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023651) (lf 6493893502061884063756) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 123154362794038) (lf 846777896155938854) (lf 14026940557)) (node (lf 69823216705591) (lf 8855274920576303972398) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369933) (lf 1080981565830103126) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 8117423153333391573004) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627475) (lf 1135020364721520718) (lf 7969876249829001691198) (lf 12550627475)) (node (lf 5436416071) (lf 1144027563506122806) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 124807187382286) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391797) (lf 7969669061156398088212) (lf 3391797) (lf 3391797))) (node (node (lf 1035920284480454790) (lf 138547525812324) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920481182758551566) (lf 9150548933142830039098) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315693645) (lf 1022421580024102948) (lf 7315693645) (lf 7315693645)) (node (lf 3440993) (lf 120956211920916) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3342697) (lf 990895282181603350) (lf 286739)) (node (lf 15637749925) (lf 1144050653854679160) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192721) (lf 927853679062138956) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 1022435874480783408) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 126454441484390) (lf 8560145022098342395936) (lf 13624254603)) (node (lf 3825508373) (lf 138549069316180) (lf 3825508373) (lf 3825508373)) (node (lf 16577650839) (lf 8855473096552094679118) (lf 16577650839) (lf 16577650839)) (node (lf 2023543) (lf 82472767504396) (lf 2023543) (lf 2023543))) (node (node (lf 696341) (lf 963872583764852794) (lf 120957419880486) (lf 696341)) (node (lf 12819243169) (lf 1080959575597416494) (lf 12819243169) (lf 12819243169)) (node (lf 1695903) (lf 9371981940512506298464) (lf 1695903) (lf 1695903)) (node (lf 3416479) (lf 6124994650483552600078) (lf 3416479) (lf 3416479))) (node (node (lf 10805829783) (lf 136347495596039) (lf 8117504250012521594950) (lf 10805829783)) (node (lf 13893214411) (lf 1144037459110920246) (lf 13893214411) (lf 13893214411)) (node (lf 108807456308923179341512744) (lf 972858890016981012) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244351) (lf 7231862348601457147924) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 3424627) (lf 7674566195271317061658) (lf 1597603)) (node (lf 1351106279309082636) (lf 1144009973467955246) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 132506252353681) (lf 8265105227498765598796) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 1540195) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81605370723237347941498886) (lf 95666437783598) (lf 7231871364596804927524) (lf 81605370723237347941498886)) (node (lf 3825655849) (lf 131951999451236) (lf 3825655849) (lf 3825655849)) (node (lf 103972048137830297449857048) (lf 123152013983828) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16577781975) (lf 846766899294666764) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 927853682350473292) (lf 12617973816) (lf 1677910037)) (node (lf 13624729795) (lf 9371981913024715604014) (lf 13624729795) (lf 13624729795)) (node (lf 12986944727638820388896) (lf 9372063008604333998182) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227927) (lf 7969732108252646506510) (lf 3227927) (lf 3227927))) (node (node (lf 15100813471) (lf 1117010364258517078) (lf 15100813471) (lf 15100813471)) (node (lf 100344827939109294114947140) (lf 7896125300132025040954) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909421) (lf 15234940950) (lf 909421) (lf 909421)) (node (lf 3457357) (lf 96766955749396) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 3441021) (lf 972880883940524058) (lf 1237127)) (node (lf 97318524477583) (lf 1008908581716361274) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995625029) (lf 1144026463994675276) (lf 51132995625029) (lf 51132995625029)) (node (lf 958515) (lf 13959454800) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 112159112134710) (lf 8560145024297365651492) (lf 2214731789)) (node (lf 103916399648923) (lf 95663149203502) (lf 103916399648923) (lf 103916399648923)) (node (lf 1663131) (lf 1135039055815114836) (lf 1663131) (lf 1663131)) (node (lf 1121531563521802424) (lf 846777894411108364) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563877013) (lf 1135019265209892940) (lf 972885284268736580) (lf 14563877013)) (node (lf 98531217785703672605851654) (lf 963882476215304246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 1022431474018287628) (lf 1859779) (lf 1859779)) (node (lf 3440941) (lf 12617629710) (lf 3440941) (lf 3440941))) (node (node (lf 92370051022980) (lf 1144037459715145824) (lf 92370051022980) (lf 92370051022980)) (node (lf 130306960629901) (lf 963872580610719802) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958091) (lf 124807187529760) (lf 1958091) (lf 1958091)) (node (lf 3359063) (lf 8560145015501272629268) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1384593) (lf 10604306486) (lf 90170691190816) (lf 1384593)) (node (lf 11879702673) (lf 1144026466142371916) (lf 11879702673) (lf 11879702673)) (node (lf 48934106488855) (lf 8265105228598277226574) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 8117206980551277395980) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252850316) (lf 126452897726518) (lf 7969822193439333613606) (lf 7674638256168252850316)) (node (lf 1432213954964668462) (lf 7896125293534955274286) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 139103322218701) (lf 9298194958719975735382) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104597410012) (lf 8560181039900245147660) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 2214813709) (lf 117656670355540) (lf 8117459209618201296958) (lf 2214813709)) (node (lf 5973286981) (lf 126450682986550) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 15234875406) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522869) (lf 846761402273316884) (lf 3522869) (lf 3522869))) (node (node (lf 2751782949) (lf 1080990361923141637) (lf 2751782949) (lf 2751782949)) (node (lf 14027448519) (lf 8486511182484352008250) (lf 14027448519) (lf 14027448519)) (node (lf 893005) (lf 1022413883576811558) (lf 893005) (lf 893005)) (node (lf 3375461) (lf 84672461881366) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 107762206408726) (lf 1204357)) (node (lf 1400875) (lf 95668115259438) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461164236816) (lf 8855365009061525962828) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718439) (lf 1022421581366280248) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476885643) (lf 136350046134392) (lf 7969885240535582031904) (lf 11476885643)) (node (lf 11363716797751540088852) (lf 1035945572643422294) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 66526426882133) (lf 9150666037728258162766) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 7674539165976971395084) (lf 8121147447) (lf 8121147447))) (node (node (lf 10201768068) (lf 102263507681338) (lf 855787295105073200) (lf 10201768068)) (node (lf 12416589985) (lf 8855401021365870575662) (lf 12416589985) (lf 12416589985)) (node (lf 17114521759) (lf 9298276029010826690656) (lf 17114521759) (lf 17114521759)) (node (lf 3383707) (lf 7010456380421731205134) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 138546787287047) (lf 120959567364166) (lf 10671579287)) (node (lf 1695947) (lf 138546787418166) (lf 1695947) (lf 1695947)) (node (lf 132506789404873) (lf 1044959918052671508) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178821) (lf 6494001592850987663380) (lf 3178821) (lf 3178821)))) (node (node (node (lf 172037) (lf 3252619) (lf 846766900234190874) (lf 172037)) (node (lf 1351139265060569100) (lf 10603888694) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 8855446076609906966672) (lf 9150548943038434689100) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057856721) (lf 12751495230) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 113811198713999) (lf 95666437914670) (lf 846773497975144484) (lf 113811198713999)) (node (lf 8120639513) (lf 1080990365010231398) (lf 8120639513) (lf 8120639513)) (node (lf 136904298930377) (lf 1135030259721961556) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164280) (lf 90169349013516) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797333) (lf 963882479503720524) (lf 8560145035292481929272) (lf 2214797333)) (node (lf 55531042054213) (lf 918836583665713206) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101272273) (lf 9372081028500401651824) (lf 15101272273) (lf 15101272273)) (node (lf 3162395) (lf 8117315068041846112270) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 1144031961552699397) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114897932) (lf 8855355991966666555450) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 892971) (lf 1022418280818081818) (lf 892971) (lf 892971)) (node (lf 3440975) (lf 8117396136133673811988) (lf 3440975) (lf 3440975)))) (node (node (node (lf 598033) (lf 3359103) (lf 7969849208440028119066) (lf 598033)) (node (lf 105015105872015) (lf 1116994972773449786) (lf 105015105872015) (lf 105015105872015)) (node (lf 51133264076821) (lf 9371981929517390020684) (lf 51133264076821) (lf 51133264076821)) (node (lf 811091) (lf 14496325720) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 8926167094) (lf 108862657576996) (lf 5436088337)) (node (lf 855787295844221082) (lf 1144009971319881774) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057749) (lf 1144052852273938516) (lf 68725987057749) (lf 68725987057749)) (node (lf 1024123) (lf 101164465455116) (lf 1024123) (lf 1024123))) (node (node (lf 7969822190145161576596) (lf 1008919575154917454) (lf 13289095238) (lf 7969822190145161576596)) (node (lf 127008023109831) (lf 1080976068271767606) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280612) (lf 15234859020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359023) (lf 107761669537806) (lf 3359023) (lf 3359023))) (node (node (lf 1368103) (lf 131950321729636) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 1080966172667183162) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 1022435873407041568) (lf 1663147) (lf 1663147)) (node (lf 3490135) (lf 107762072190996) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646761) (lf 113260301500421) (lf 91270202834976) (lf 1646761)) (node (lf 1080961229026295952) (lf 113260301680718) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511405016791359471638) (lf 9150548944137946316878) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389599349) (lf 6124985642184786214924) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812127763) (lf 138547391594550) (lf 12617826342) (lf 1812127763)) (node (lf 12819226783) (lf 8855355985369596788782) (lf 12819226783) (lf 12819226783)) (node (lf 2089185) (lf 9372026971011221946454) (lf 2089185) (lf 2089185)) (node (lf 1139544861982818492) (lf 8117540246923703418892) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 6241345549) (lf 6711574533) (lf 114361960628286) (lf 6241345549)) (node (lf 7047159881) (lf 1008923970718318646) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 1022405086275698708) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 8117261028144852451348) (lf 3522871) (lf 3522871))) (node (node (lf 3288670245) (lf 1117019160485757030) (lf 3288670245) (lf 3288670245)) (node (lf 13893197967) (lf 9371954898024021098554) (lf 13893197967) (lf 13893197967)) (node (lf 138554573168844) (lf 1022425978204897318) (lf 138554573168844) (lf 138554573168844)) (node (lf 3506533) (lf 7969714098252183502870) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 114359276273686) (lf 1204359)) (node (lf 11745452195) (lf 95668115505198) (lf 11745452195) (lf 11745452195)) (node (lf 123709085573265) (lf 963882476215369804) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718383) (lf 1022435875017654328) (lf 17114718383) (lf 17114718383))) (node (node (lf 630797) (lf 138549069406332) (lf 114359947362336) (lf 630797)) (node (lf 34638441930791) (lf 1144031963700510806) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287332425) (lf 9372062995410194464846) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798679) (lf 6493974566855176880140) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044238889312262) (lf 1116994970222804997) (lf 7674728336952530599984) (lf 10256777044238889312262)) (node (lf 104466222547104) (lf 8855446057362144362542) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332555800657) (lf 1117019159478976612) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260681) (lf 6125039686479826386958) (lf 3260681) (lf 3260681))) (node (node (lf 12819095703) (lf 1008923973335646294) (lf 127557308317776) (lf 12819095703)) (node (lf 51132458688581) (lf 1135033558256894006) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803273) (lf 1022407285433204758) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 8560036929110215540756) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1220741) (lf 3449251) (lf 91269800181786) (lf 1220741)) (node (lf 34637904994319) (lf 126454441230390) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839167571) (lf 8486511192379956658252) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 1022431477910601798) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7600842263877932630150) (lf 1080959577006932014) (lf 846777896021721124) (lf 7600842263877932630150)) (node (lf 136351858360472) (lf 1117024659587399792) (lf 136351858360472) (lf 136351858360472)) (node (lf 1117015867454570648) (lf 136347495727188) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775456441) (lf 7969741114352389636108) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5972959257) (lf 1035940071326973957) (lf 8117450199120411656248) (lf 5972959257)) (node (lf 97926681115941660810297348) (lf 1008908577555300406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961569) (lf 1022399588180606988) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178785) (lf 7969786151448175050766) (lf 3178785) (lf 3178785))) (node (node (lf 11476983971) (lf 1035951068658057312) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301381) (lf 7896134307331279798330) (lf 121510062301381) (lf 121510062301381)) (node (lf 811051) (lf 1022435873004388378) (lf 811051) (lf 811051)) (node (lf 3260753) (lf 936852086518841364) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253511) (lf 3473791) (lf 114359544709146) (lf 1253511)) (node (lf 8781505959783715651726) (lf 112160789921868) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400632900) (lf 9372062994310682837068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023669) (lf 15235514460) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 117653515976711) (lf 127554355527716) (lf 11879456911)) (node (lf 16980091067) (lf 7896044228741662457902) (lf 16980091067) (lf 16980091067)) (node (lf 8389402717) (lf 9150593984532266614870) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 1044938477039058956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1270046982567772170) (lf 1035941170838618117) (lf 14497054808) (lf 1270046982567772170)) (node (lf 8486466157489772093574) (lf 1008919572671742006) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 1022407284896333838) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 120955809267726) (lf 3244337) (lf 3244337))) (node (node (lf 88859811120682653817520134) (lf 136348368306276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028331806791) (lf 8265105217603160948794) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389533805) (lf 1022408385884373028) (lf 8389533805) (lf 8389533805)) (node (lf 3277145) (lf 8117504222524730900500) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1812045835) (lf 117658348478550) (lf 96767761055776) (lf 1812045835)) (node (lf 417827) (lf 1135020366399242318) (lf 417827) (lf 417827)) (node (lf 14564384967) (lf 8855446074954330406990) (lf 14564384967) (lf 14564384967)) (node (lf 8389566565) (lf 7231790286609372577804) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161191059) (lf 139646432886791) (lf 8117423167627042734118) (lf 14161191059)) (node (lf 140200551866543) (lf 7896134300734210031662) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101255839) (lf 1035951066443448416) (lf 15101255839) (lf 15101255839)) (node (lf 1720444884832141374) (lf 6124985643284297842702) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 6241296397) (lf 126450682986501) (lf 127556100358206) (lf 6241296397)) (node (lf 15638012103) (lf 1117010363385823286) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 1022413882368851988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309881) (lf 846764700808249364) (lf 3309881) (lf 3309881))) (node (node (lf 7046832169) (lf 1144040758115811430) (lf 7046832169) (lf 7046832169)) (node (lf 8781587041621250719886) (lf 8855473085556978401338) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211023) (lf 15235072038) (lf 7584211023) (lf 7584211023)) (node (lf 3424615) (lf 846767999477399574) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 155659) (lf 3228009) (lf 7674674279463350894614) (lf 155659)) (node (lf 15637749927) (lf 1144046255673950320) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192783) (lf 9372026955618059157562) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 936845486160740400) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597722763) (lf 10604290148) (lf 12617777184) (lf 9597722763)) (node (lf 3825623077) (lf 126454441230420) (lf 3825623077) (lf 3825623077)) (node (lf 14430134423) (lf 1117005965339426894) (lf 14430134423) (lf 14430134423)) (node (lf 958549) (lf 6051207673089068548108) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 102260219002885) (lf 108862791794726) (lf 14161240211)) (node (lf 12819341473) (lf 1008901980485746734) (lf 12819341473) (lf 12819341473)) (node (lf 2089175) (lf 8855473106447699329120) (lf 2089175) (lf 2089175)) (node (lf 140204243271870) (lf 8559955861018387841038) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805829787) (lf 131950455947348) (lf 114362363281476) (lf 10805829787)) (node (lf 15638077641) (lf 1080987063388209206) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738633) (lf 855765299705135124) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506491) (lf 6125057704176870785044) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3539313) (lf 6789122479731647971354) (lf 1597579)) (node (lf 837765199679471754) (lf 1080959578684653614) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085556881) (lf 1117004865827668044) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129454063665) (lf 120958896332892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 837765197128482862) (lf 6789149506826970382372) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1135030262003892320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103971162662587912732344344) (lf 1117010363385823316) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130775) (lf 7969714092754625363980) (lf 16712130775) (lf 16712130775))) (node (node (lf 963857191877664902) (lf 1135009369739460666) (lf 120958090969136) (lf 963857191877664902)) (node (lf 5033730115) (lf 1144009971320258606) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401323098144) (lf 1144052852273938532) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260687) (lf 6125057700878335901710) (lf 3260687) (lf 3260687))) (node (node (lf 1297089471455625232) (lf 1035945571099918422) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 51132727140365) (lf 1144052852273938486) (lf 51132727140365) (lf 51132727140365)) (node (lf 1117020816129196200) (lf 1022431474689376278) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375437) (lf 7674638249566820237332) (lf 3375437) (lf 3375437)))) (node (node (node (lf 319495) (lf 3375485) (lf 8117396139432208695322) (lf 319495)) (node (lf 97318524510375) (lf 918836589168787514) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728659) (lf 1080976068271964236) (lf 1728659) (lf 1728659)) (node (lf 974965) (lf 1022435876628267088) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 1144009971924451374) (lf 12617809956) (lf 2214731791)) (node (lf 105016045559987) (lf 1144052854421438588) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810635) (lf 1135033558256894036) (lf 1810635) (lf 1810635)) (node (lf 136904835801273) (lf 7969786150348663422988) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563877015) (lf 1117004865827602437) (lf 127555697705016) (lf 14563877015)) (node (lf 1630279) (lf 1144016568389681206) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 1022418279878557708) (lf 843875) (lf 843875)) (node (lf 3260711) (lf 101164599672846) (lf 3260711) (lf 3260711))) (node (node (lf 6778298403) (lf 1135030260326170720) (lf 6778298403) (lf 6778298403)) (node (lf 130306960629957) (lf 9150512904345811009594) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941707) (lf 1022408385615937568) (lf 1941707) (lf 1941707)) (node (lf 3473749) (lf 7231979442191768993812) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1384581) (lf 95668115922990) (lf 6125057710773940551712) (lf 1384581)) (node (lf 7583703081) (lf 1080976071359070284) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 1117005965339295822) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 7010402336126691033100) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 8926298166) (lf 7010591501604692099110) (lf 11879587985)) (node (lf 69823216705583) (lf 9150422825756193669166) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 1135024762163855446) (lf 15101305037) (lf 15101305037)) (node (lf 1711436585663037532) (lf 8560145011103226118156) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12550627467) (lf 1135020364855738446) (lf 8117450202418946539582) (lf 12550627467)) (node (lf 5973286983) (lf 117653516222518) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 1022425976594284558) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 82473304375316) (lf 3424565) (lf 3424565))) (node (node (lf 1035923583082487942) (lf 139646433263621) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322920481182758518798) (lf 9298122885732774887482) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 893029) (lf 1022425978070679588) (lf 893029) (lf 893029)) (node (lf 3473761) (lf 127553281785876) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548883) (lf 3359083) (lf 12617695254) (lf 548883)) (node (lf 12416589993) (lf 1144052852273938437) (lf 12416589993) (lf 12416589993)) (node (lf 101553310987325458780586000) (lf 7896134317226884448332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114734831) (lf 1044959919931719728) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403045515) (lf 126454441500774) (lf 104464342564896) (lf 10403045515)) (node (lf 7852040213) (lf 139648580960340) (lf 7852040213) (lf 7852040213)) (node (lf 9076770979996205891734) (lf 9150621001731984375886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 5903651734897633214476) (lf 8523817079) (lf 8523817079))) (node (node (lf 83572884127876) (lf 1008908580038639674) (lf 127554489745446) (lf 83572884127876)) (node (lf 12685090993) (lf 1135002771931168814) (lf 12685090993) (lf 12685090993)) (node (lf 2089119) (lf 9150666047623862812768) (lf 2089119) (lf 2089119)) (node (lf 3449251) (lf 7305586271203111387150) (lf 3449251) (lf 3449251))) (node (node (lf 10805829775) (lf 136348502523988) (lf 8560226107782356140102) (lf 10805829775)) (node (lf 13758980291) (lf 126450683117622) (lf 13758980291) (lf 13758980291)) (node (lf 108807751456828358694338600) (lf 1022435872601735188) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309887) (lf 7969732111551181389844) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 7969714100451206758426) (lf 7158066364012550996100)) (node (lf 1351139265060618276) (lf 102265185058870) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 8855446076609906966728) (lf 963882477154910284) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074449) (lf 1859772) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9961593105863934074886) (lf 95666572001326) (lf 7305658340891777351716) (lf 9961593105863934074886)) (node (lf 3825655833) (lf 136350046027876) (lf 3825655833) (lf 3825655833)) (node (lf 136904298930391) (lf 1035951066443415636) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 7010501415318493364236) (lf 2039929) (lf 2039929))) (node (node (lf 2214797335) (lf 927853682484691020) (lf 7231979461982978293816) (lf 2214797335)) (node (lf 14161600707) (lf 9372026949020989390894) (lf 14161600707) (lf 14161600707)) (node (lf 15101305049) (lf 9372081023002843512934) (lf 15101305049) (lf 15101305049)) (node (lf 3277079) (lf 8560027918612425900046) (lf 3277079) (lf 3277079))) (node (node (lf 15100813465) (lf 1117010363385823239) (lf 15100813465) (lf 15100813465)) (node (lf 100344237589254090412032012) (lf 8265060181606887161914) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893027) (lf 1022405086678351898) (lf 893027) (lf 893027)) (node (lf 3490125) (lf 846777894947979284) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 3473789) (lf 990895282450038810) (lf 1368199)) (node (lf 131403519221927) (lf 102265185402938) (lf 131403519221927) (lf 131403519221927)) (node (lf 46734814781461) (lf 8855473095452583051340) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 15235416144) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 113258623778870) (lf 104464611000356) (lf 3288473613)) (node (lf 103916399583387) (lf 1008901980485500974) (lf 103916399583387) (lf 103916399583387)) (node (lf 120960373571738) (lf 1144046255204073556) (lf 120960373571738) (lf 120960373571738)) (node (lf 9187586568371679461560) (lf 7231952416195958210572) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416458905) (lf 1144026464464650316) (lf 990899682778251332) (lf 12416458905)) (node (lf 98531217821732469624815622) (lf 1008918473160097846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 1022435872064864268) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 8117423154432903200782) (lf 3457325) (lf 3457325))) (node (node (lf 92370051022980) (lf 126450683117573) (lf 92370051022980) (lf 92370051022980)) (node (lf 8707854109071898132676) (lf 1008908577555513402) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958059) (lf 1022424878290599968) (lf 1958059) (lf 1958059)) (node (lf 3408215) (lf 104463537258516) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646737) (lf 102265185673274) (lf 6789149504627947126816) (lf 1646737)) (node (lf 16174686383) (lf 113260301549646) (lf 16174686383) (lf 16174686383)) (node (lf 47834326425623) (lf 963883576666538062) (lf 47834326425623) (lf 47834326425623)) (node (lf 1728691) (lf 78074720927756) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 131950321729590) (lf 8560118003799113007142) (lf 1204243)) (node (lf 12819325103) (lf 8265060175009817395246) (lf 12819325103) (lf 12819325103)) (node (lf 138553499295948) (lf 9371981935014948159574) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104597409980) (lf 108861046964236) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 6241394715) (lf 117656804573268) (lf 108864402407486) (lf 6241394715)) (node (lf 7047028805) (lf 131948912214070) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 675621314609987604) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408183) (lf 7010456383720266088468) (lf 3408183) (lf 3408183))) (node (node (lf 3288670247) (lf 1080990363332509798) (lf 3288670247) (lf 3288670247)) (node (lf 114912858267791) (lf 8855446063959214129210) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980517101) (lf 1022418281623388198) (lf 16980517101) (lf 16980517101)) (node (lf 3391845) (lf 6125039690877872898070) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3539307) (lf 7969885235038023893014) (lf 1335429)) (node (lf 385067) (lf 837765198806204462) (lf 385067) (lf 385067)) (node (lf 132505178595533) (lf 9150512914241415659596) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 882806688678707256) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 136350046150776) (lf 108862389141536) (lf 13624369291)) (node (lf 1387172460260261908) (lf 1080981568917209174) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 48934106603545) (lf 9298239990318203011150) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800679) (lf 7969687071156861091852) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 102261292744711) (lf 12617908272) (lf 1237015)) (node (lf 855787295642878112) (lf 9298122879135705120814) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 17114456223) (lf 9372063005305799114848) (lf 17114456223) (lf 17114456223)) (node (lf 3178761) (lf 7969687072256372719630) (lf 3178761) (lf 3178761))) (node (node (lf 10671579279) (lf 138547525812308) (lf 8117540284307098763344) (lf 10671579279)) (node (lf 1663171) (lf 139646433263670) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 9932922900) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195205) (lf 7010510426915794632724) (lf 3195205) (lf 3195205)))) (node (node (node (lf 303109) (lf 3375481) (lf 90170288537626) (lf 303109)) (node (lf 1433647) (lf 117658348077110) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906933904) (lf 9298122895628379537484) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856689) (lf 15235268670) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113811198828687) (lf 1035923578652311557) (lf 7010555471708161441828) (lf 113811198828687)) (node (lf 11511308765289750265880) (lf 1117019162029260902) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930329) (lf 1144037459110920276) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466033208) (lf 846767998806310924) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410069) (lf 112156897542149) (lf 104465953177656) (lf 3825410069)) (node (lf 55531042086981) (lf 927843783054671926) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272225) (lf 9372081032898448162936) (lf 15101272225) (lf 15101272225)) (node (lf 3195163) (lf 8560036925811680657422) (lf 3195163) (lf 3195163))) (node (node (lf 11208532131) (lf 1144031961552699399) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 9150503897146556252218) (lf 114912724082829) (lf 114912724082829)) (node (lf 909411) (lf 124807187480602) (lf 909411) (lf 909411)) (node (lf 3457359) (lf 101165002326036) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 8117423161029972967450) (lf 79791760605869320014184452)) (node (lf 7010555477762724118670) (lf 1135009371282964538) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327403610181) (lf 9150666036628746534988) (lf 64327403610181) (lf 64327403610181)) (node (lf 811059) (lf 15235481688) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 5637586951) (lf 114360215797796) (lf 5436219409)) (node (lf 855787295844155546) (lf 7527109347266800336942) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321749) (lf 1008923970986836054) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 855787292689154060) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 1008919575289135182) (lf 990906279848018000) (lf 1269787)) (node (lf 7896134315035445444742) (lf 1144026463994478646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076771388835266596) (lf 1022398488803180558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408175) (lf 108861181181966) (lf 3408175) (lf 3408175))) (node (node (lf 56628540203047) (lf 131948912345095) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854107422429315212) (lf 1116994970223018042) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986468854513834) (lf 1022438072430329888) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3178841) (lf 8560181044298291658772) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7379454317793767374980) (lf 113260301967438) (lf 7674638256163890004000) (lf 7379454317793767374980)) (node (lf 1466419) (lf 1035941174596911182) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 9298122896727891165262) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131109) (lf 6789068428839538032652) (lf 8121131109) (lf 8121131109))) (node (node (lf 10134659219) (lf 138547525812278) (lf 7231979452087373643814) (lf 10134659219)) (node (lf 17114325167) (lf 9298077843139431333934) (lf 17114325167) (lf 17114325167)) (node (lf 1843359) (lf 9298276023513268551766) (lf 1843359) (lf 1843359)) (node (lf 2089087) (lf 118756651761676) (lf 2089087) (lf 2089087))) (node (node (lf 2214764557) (lf 8926298196) (lf 8117540274411494113342) (lf 2214764557)) (node (lf 13490512069) (lf 117654455762998) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 1022408384810631188) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178809) (lf 84672327663636) (lf 3178809) (lf 3178809))) (node (node (lf 3825541157) (lf 1135033558256893957) (lf 3825541157) (lf 3825541157)) (node (lf 16040714439) (lf 1035930175722520634) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 1022435873809694758) (lf 1957999) (lf 1957999)) (node (lf 3539301) (lf 87970996813846) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 118757322850326) (lf 1335431)) (node (lf 12550791339) (lf 963865988372807726) (lf 12550791339) (lf 12550791339)) (node (lf 132505178595473) (lf 1008918473160163404) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040714415) (lf 1044959920468590648) (lf 16040714415) (lf 16040714415))) (node (node (lf 79174300680324) (lf 139648581017726) (lf 8117540257918819696672) (lf 79174300680324)) (node (lf 34638441930775) (lf 123155906330720) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769429) (lf 9372081009808703979598) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 6789122472035066576908) (lf 7986798647) (lf 7986798647))) (node (node (lf 118207768879251) (lf 1116994971095728186) (lf 107763951239216) (lf 118207768879251)) (node (lf 104465954111648) (lf 9150593962542034059310) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555800609) (lf 1135033558256894052) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293449) (lf 6493974567954688507918) (lf 3293449) (lf 3293449))) (node (node (lf 7010483411371519295630) (lf 117654455762951) (lf 120960775323736) (lf 7010483411371519295630)) (node (lf 42336231399437) (lf 1144040757645852726) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 1022408384944848918) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 91269397528596) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1351813) (lf 3506553) (lf 7010555466210603302938) (lf 1351813)) (node (lf 34637770711055) (lf 131951999451190) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839151171) (lf 8855446073854818779212) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367919587504) (lf 1022435875957178438) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7600842271574581174406) (lf 1116988374025961518) (lf 7010591500505180471332) (lf 7600842271574581174406)) (node (lf 1531963) (lf 1135039058096914544) (lf 1531963) (lf 1531963)) (node (lf 1117012018962432152) (lf 138546787418196) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775325369) (lf 91268860657676) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5973155865) (lf 1035940073407561804) (lf 114361557975096) (lf 5973155865)) (node (lf 918844288368394372) (lf 102261292744758) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890896033) (lf 1022401787203895308) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244321) (lf 8117360104038119899150) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 1080987064797626464) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 8265069188806141919290) (lf 114912724033677) (lf 114912724033677)) (node (lf 614443) (lf 1022438072027676698) (lf 614443) (lf 614443)) (node (lf 3342673) (lf 972880883537870868) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384583) (lf 3506559) (lf 8117540254620284813338) (lf 1384583)) (node (lf 8781505959783715618958) (lf 963882481047224396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762089264516544363790356) (lf 9372081008709192351820) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007267) (lf 15571116136) (lf 2007267) (lf 2007267))) (node (node (lf 14026940559) (lf 123151745204229) (lf 7010555472807673069606) (lf 14026940559)) (node (lf 16912982202) (lf 8264979110216524578862) (lf 16912982202) (lf 16912982202)) (node (lf 68725718556749) (lf 9298167937122211463254) (lf 68725718556749) (lf 68725718556749)) (node (lf 1711436586065756268) (lf 12617613324) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 102815008776339) (lf 1080977169192976462) (lf 14765490268) (lf 102815008776339)) (node (lf 8486466157489704943750) (lf 1080977167783411766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 1022408384407977998) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 127552879132686) (lf 3260721) (lf 3260721))) (node (node (lf 127005338427555) (lf 136347495727111) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535523106831) (lf 963872581550260282) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 1022413883442593828) (lf 7584194637) (lf 7584194637)) (node (lf 3318163) (lf 114359142055956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 123155906297861) (lf 7969822190140798730272) (lf 2885787659)) (node (lf 3959873587) (lf 1144027565653999694) (lf 3959873587) (lf 3959873587)) (node (lf 16577667287) (lf 9150593980134220103758) (lf 16577667287) (lf 16577667287)) (node (lf 8389566549) (lf 7674512144379207122956) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403111059) (lf 139647037456438) (lf 8560145025396877279270) (lf 10403111059)) (node (lf 140200551768223) (lf 8265069182209072152622) (lf 140200551768223) (lf 140200551768223)) (node (lf 17114603727) (lf 1080987063388242016) (lf 17114603727) (lf 17114603727)) (node (lf 1720444884832075838) (lf 6493920524759159963662) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1279072873453092876) (lf 126452763508820) (lf 7674737355146901635140) (lf 1279072873453092876)) (node (lf 14027399365) (lf 1135024762163740726) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243913) (lf 1022418280415428628) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359035) (lf 7010483405318030360596) (lf 3359035) (lf 3359035))) (node (node (lf 7046897705) (lf 1144040758250029158) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 9150620990736868098106) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 1022418282294476848) (lf 7584210991) (lf 7584210991)) (node (lf 3457383) (lf 7674593214670058078230) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286731) (lf 3260777) (lf 101165136543766) (lf 286731)) (node (lf 11879653541) (lf 1135043454465704056) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192781) (lf 9372062984415078187066) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735087) (lf 1022431476434206768) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403029131) (lf 10604306532) (lf 7231979448788838760480) (lf 10403029131)) (node (lf 3825623061) (lf 131951999451220) (lf 3825623061) (lf 3825623061)) (node (lf 16577650887) (lf 1135020364117344334) (lf 16577650887) (lf 16577650887)) (node (lf 16980582645) (lf 6124994649384040972300) (lf 16980582645) (lf 16980582645))) (node (node (lf 7748434236364146507923) (lf 102263507550266) (lf 114360350015526) (lf 7748434236364146507923)) (node (lf 12819308721) (lf 95664223191086) (lf 12819308721) (lf 12819308721)) (node (lf 1761439) (lf 9150621011627589025888) (lf 1761439) (lf 1761439)) (node (lf 3162371) (lf 81373390077966) (lf 3162371) (lf 3162371))) (node (node (lf 88521357582479) (lf 136347495596037) (lf 120959433146436) (lf 88521357582479)) (node (lf 15638143177) (lf 1117015860944044086) (lf 15638143177) (lf 15638143177)) (node (lf 66527500738601) (lf 1022425976996937748) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522875) (lf 846766899831537684) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3359091) (lf 846764701210902554) (lf 1335443)) (node (lf 2885984269) (lf 1116988375703683118) (lf 2885984269) (lf 2885984269)) (node (lf 132505178579089) (lf 1135019264605585484) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992464) (lf 120958896529500) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9961448974183116652550) (lf 918829990421299246) (lf 846768000416923684) (lf 9961448974183116652550)) (node (lf 93696104730988573316399126) (lf 1144037461258649696) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103972048106303450790821912) (lf 1135024762163740756) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783975) (lf 87970325725196) (lf 17114783975) (lf 17114783975))) (node (node (lf 963857191810515078) (lf 1144016568389681157) (lf 127555160834096) (lf 963857191810515078)) (node (lf 13356277955) (lf 8855473078959908634670) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401323032608) (lf 9298240003512342544486) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3293455) (lf 7010501416418004992014) (lf 3293455) (lf 3293455))) (node (node (lf 10805829785) (lf 1080981567239487574) (lf 10805829785) (lf 10805829785)) (node (lf 51132458639373) (lf 7600977394952135344186) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052579047833768) (lf 1022438071759241238) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391821) (lf 7969786154746709934100) (lf 3391821) (lf 3391821)))) (node (node (node (lf 581639) (lf 3391869) (lf 101165404979226) (lf 581639)) (node (lf 97318524510351) (lf 927843788423544890) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972369477) (lf 1117004865827799116) (lf 48933972369477) (lf 48933972369477)) (node (lf 958563) (lf 1022438075651555408) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 102263507337270) (lf 7231979450987862016036) (lf 3288473615)) (node (lf 105016045559963) (lf 837765192095285294) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810587) (lf 1144040757645852756) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 8117360102938608271372) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805780629) (lf 1117004866700378188) (lf 990896384243367998) (lf 10805780629)) (node (lf 56630687948871) (lf 927853678659469366) (lf 56630687948871) (lf 56630687948871)) (node (lf 811075) (lf 124807187365900) (lf 811075) (lf 811075)) (node (lf 3309863) (lf 990895281644732430) (lf 3309863) (lf 3309863))) (node (node (lf 335909) (lf 1135030260460388448) (lf 335909) (lf 335909)) (node (lf 121509793800333) (lf 9298086856935755857978) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941675) (lf 1022413883174158368) (lf 1941675) (lf 1941675)) (node (lf 3490133) (lf 7969849205141493235732) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646725) (lf 10604290102) (lf 846766900636844064) (lf 1646725)) (node (lf 11216124826914795094032) (lf 1117004868378099788) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106587207) (lf 1135020364117213262) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023603) (lf 7674485122781442850828) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 9060515894) (lf 7231952430489609371686) (lf 14027071633)) (node (lf 69823216672815) (lf 9371783754641110941742) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980386013) (lf 1144031961552814166) (lf 16980386013) (lf 16980386013)) (node (lf 139104664395965) (lf 104463000387596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 837756402512576650) (lf 1144027563976278094) (lf 107764890763326) (lf 837756402512576650)) (node (lf 7047028807) (lf 123151745450038) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 1022431474152505358) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473717) (lf 6493947549655459119124) (lf 3473717) (lf 3473717))) (node (node (lf 1035923583015338118) (lf 139646903238756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 9371909862027747311674) (lf 14027448523) (lf 14027448523)) (node (lf 8389501005) (lf 1044959919126413348) (lf 8389501005) (lf 8389501005)) (node (lf 3490145) (lf 6125012669280108625942) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 7674701301061115166742) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 1144052852743716988) (lf 15637815465) (lf 15637815465)) (node (lf 101553901283135817486237712) (lf 8265069198701746569292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194319) (lf 15235153968) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 131951999623280) (lf 107762877497376) (lf 11476787339)) (node (lf 1387172460663029796) (lf 1008923974879150166) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1777753) (lf 9298194954321929224270) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 6789095450437302304780) (lf 8121147495) (lf 8121147495))) (node (node (lf 83572884127876) (lf 1008908580172857402) (lf 846777896827027504) (lf 83572884127876)) (node (lf 12685090977) (lf 1144009971320127534) (lf 12685090977) (lf 12685090977)) (node (lf 17114521807) (lf 9298240000213807661152) (lf 17114521807) (lf 17114521807)) (node (lf 3482023) (lf 82472901722126) (lf 3482023) (lf 3482023))) (node (node (lf 12819112095) (lf 138546787287045) (lf 114362497499206) (lf 12819112095)) (node (lf 1679563) (lf 131948912345142) (lf 1679563) (lf 1679563)) (node (lf 108807751488355205353373736) (lf 990873288526495764) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3350935) (lf 8117306064141126238228) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3506547) (lf 87971265249306) (lf 1089541)) (node (lf 1351139265060618252) (lf 112160789856310) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 8265082710607389065360) (lf 8486466156383682871372) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192074417) (lf 972881979761164350) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 96216999387275) (lf 1008901983103090734) (lf 7969741127546529169444) (lf 96216999387275)) (node (lf 8120639543) (lf 138549069316196) (lf 8120639543) (lf 8120639543)) (node (lf 136903762043081) (lf 1080987063388209236) (lf 136903762043081) (lf 136903762043081)) (node (lf 66527500640313) (lf 7231862344203410636812) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410071) (lf 112155823800325) (lf 7674701319752812838968) (lf 3825410071)) (node (lf 8338874188302428700867) (lf 9372062977818008420398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305041) (lf 9298276037806919712880) (lf 15101305041) (lf 15101305041)) (node (lf 3293463) (lf 90169483231246) (lf 3293463) (lf 3293463))) (node (node (lf 15100813457) (lf 1135024762163740677) (lf 15100813457) (lf 15100813457)) (node (lf 100344827939109294114947084) (lf 918836585276473402) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007725) (lf 1022407285701640218) (lf 1007725) (lf 1007725)) (node (lf 3359055) (lf 7231952420594004721684) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1630343) (lf 3506557) (lf 1044938477978583066) (lf 1630343)) (node (lf 131403519221903) (lf 1035930179480633402) (lf 131403519221903) (lf 131403519221903)) (node (lf 51133264076869) (lf 9150621000632472748108) (lf 51133264076869) (lf 51133264076869)) (node (lf 974931) (lf 1022438076188426328) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 113254932594695) (lf 8117450188125295378468) (lf 5435957261)) (node (lf 105015911211163) (lf 95664222945326) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 1135043453861691476) (lf 1810525) (lf 1810525)) (node (lf 1121531562716496056) (lf 7674674273965792755724) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14563942553) (lf 113258623828046) (lf 13154877508) (lf 14563942553)) (node (lf 127007486189767) (lf 112156897542198) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139018789) (lf 1022438071088152588) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506477) (lf 8560145012202737745934) (lf 3506477) (lf 3506477))) (node (node (lf 11074289796) (lf 126452763508836) (lf 11074289796) (lf 11074289796)) (node (lf 8117504253868195217548) (lf 102261292957754) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859787) (lf 1022425977802244128) (lf 1859787) (lf 1859787)) (node (lf 3424599) (lf 8117450179329202356244) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384601) (lf 102265185689658) (lf 7010510433512864399392) (lf 1384601)) (node (lf 16174686377) (lf 963883580558852174) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419557713788998) (lf 8486466157483194499150) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1108019663920054450) (lf 5903624713299868942348) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1543675923) (lf 136348368306230) (lf 101166210285606) (lf 1543675923)) (node (lf 12819325087) (lf 918829988206706734) (lf 12819325087) (lf 12819325087)) (node (lf 1843415) (lf 9150666042126304673878) (lf 1843415) (lf 1843415)) (node (lf 139104597278908) (lf 8117504218126684389388) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 1812111373) (lf 123154228576340) (lf 8117504245614475083838) (lf 1812111373)) (node (lf 5973352521) (lf 138546787287094) (lf 5973352521) (lf 5973352521)) (node (lf 9076843046387410583718) (lf 1022401787740766228) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424567) (lf 7674539170375017906196) (lf 3424567) (lf 3424567))) (node (node (lf 3825541159) (lf 1080990363466727526) (lf 3825541159) (lf 3825541159)) (node (lf 16040730831) (lf 9150593969139103825978) (lf 16040730831) (lf 16040730831)) (node (lf 16175177933) (lf 124807187578918) (lf 16175177933) (lf 16175177933)) (node (lf 3424613) (lf 6789122477532624715798) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 108861718052886) (lf 1597573)) (node (lf 483371) (lf 918829992099020846) (lf 483371) (lf 483371)) (node (lf 123709085573321) (lf 9298086866831360507980) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911023) (lf 1022424879901212728) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 138549069316101) (lf 7969930276531855818784) (lf 7453250302387237781643)) (node (lf 1387172460662915092) (lf 1117010365936238678) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 53332287348809) (lf 9372026966613175435342) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800663) (lf 8117261023746805940236) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256632912558071889926) (lf 1035930177802911802) (lf 8117423173124600873008) (lf 10256632912558071889926)) (node (lf 104466222612656) (lf 9371909855430677545006) (lf 104466222612656) (lf 104466222612656)) (node (lf 1144037465017401502) (lf 9372081019704308629600) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3211529) (lf 8117261024846317568014) (lf 3211529) (lf 3211529))) (node (node (lf 12819095707) (lf 139646903238740) (lf 118761215164496) (lf 12819095707)) (node (lf 1663115) (lf 1080990361923141686) (lf 1663115) (lf 1663115)) (node (lf 136904835915977) (lf 15234924564) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260741) (lf 7231871355800711905300) (lf 3260741) (lf 3260741)))) (node (node (node (lf 565253) (lf 3408249) (lf 7010510430214329516058) (lf 565253)) (node (lf 34637904994343) (lf 123155906297910) (lf 34637904994343) (lf 34637904994343)) (node (lf 8855446076609772716176) (lf 9371909871923351961676) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057660081) (lf 1022425980218163268) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6420178585566483398790) (lf 1035923580733145134) (lf 7674638258362913259556) (lf 6420178585566483398790)) (node (lf 16711622825) (lf 1135033560538775654) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454570696) (lf 126450683117652) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113643491687329514818043960) (lf 7010510422517748121612) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5972893717) (lf 112159112331340) (lf 7674728341350577111096) (lf 5972893717)) (node (lf 97926090784102505085681668) (lf 102260219002934) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101206689) (lf 1022395190134030348) (lf 15101206689) (lf 15101206689)) (node (lf 3473693) (lf 91268994875406) (lf 3473693) (lf 3473693))) (node (node (lf 11476967587) (lf 1144031962157006934) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 9371864826031473524794) (lf 112713566560397) (lf 112713566560397)) (node (lf 909387) (lf 1022425977399590938) (lf 909387) (lf 909387)) (node (lf 3490127) (lf 855787293226024980) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1106053) (lf 3408255) (lf 104463939911706) (lf 1106053)) (node (lf 8781505959783715651750) (lf 1144016570537721914) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 9372026965513663807564) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 1044959922884509788) (lf 679987) (lf 679987))) (node (node (lf 9731956877) (lf 9060384822) (lf 8117540260117842952228) (lf 9731956877)) (node (lf 846779546229620890) (lf 7600896323561772761134) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725987057741) (lf 8486511197877514797142) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007675) (lf 972880883000999948) (lf 1007675) (lf 1007675))) (node (node (lf 3959644179) (lf 113256409186309) (lf 13960183888) (lf 3959644179)) (node (lf 8486430125394151096454) (lf 113255335444534) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 1022399588314824718) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 114358739402766) (lf 3457327) (lf 3457327))) (node (node (lf 88858040197222780681601030) (lf 131950455947364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898083468) (lf 1135009369000935482) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 1044959918857977888) (lf 1941613) (lf 1941613)) (node (lf 3211609) (lf 108861583835156) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1138699) (lf 10604290132) (lf 7969786161343779700768) (lf 1138699)) (node (lf 450611) (lf 1080977170870698062) (lf 450611) (lf 450611)) (node (lf 14564384979) (lf 9371909873022863589454) (lf 14564384979) (lf 14564384979)) (node (lf 8121131093) (lf 846758103201513484) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094675) (lf 139646432886789) (lf 7674701309857208188966) (lf 10403094675)) (node (lf 17114325151) (lf 9371864819434403758126) (lf 17114325151) (lf 17114325151)) (node (lf 15101255887) (lf 9372062999808240975958) (lf 15101255887) (lf 15101255887)) (node (lf 1720444884832141422) (lf 120955675049996) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6241394709) (lf 6711574535) (lf 118760007204926) (lf 6241394709)) (node (lf 14027399367) (lf 1035945568885194806) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 747678910258659348) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227961) (lf 6493974571253223391252) (lf 3227961) (lf 3227961))) (node (node (lf 7046766629) (lf 1135033558861054054) (lf 7046766629) (lf 7046766629)) (node (lf 13893165199) (lf 1080966172667314234) (lf 13893165199) (lf 13893165199)) (node (lf 7584211047) (lf 1022438072832983078) (lf 7584211047) (lf 7584211047)) (node (lf 3359079) (lf 6125057705276382412822) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 120956346138646) (lf 1597575)) (node (lf 11745452171) (lf 1008901984646594606) (lf 11745452171) (lf 11745452171)) (node (lf 123709085556937) (lf 112156897607756) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762097385646) (lf 15235219512) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 918813498284261508) (lf 139648581034110) (lf 118757993938976) (lf 918813498284261508)) (node (lf 31339772698647) (lf 1035951070201561184) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332377) (lf 1008923970718318676) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986667575) (lf 846764700271378444) (lf 7986667575) (lf 7986667575))) (node (node (lf 711652314142883974) (lf 1116994971229945914) (lf 108863462883376) (lf 711652314142883974)) (node (lf 103366442483872) (lf 9298167915131978907694) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332555735073) (lf 1144040757645852772) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326217) (lf 7674566188674247294990) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 117656804687958) (lf 127558113624156) (lf 1318945)) (node (lf 51132458688525) (lf 1135039055815114806) (lf 51132458688525) (lf 51132458688525)) (node (lf 1117024664621465800) (lf 1022413882503069718) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3211591) (lf 846773496901402644) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1613957) (lf 3539321) (lf 7969786158045244817434) (lf 1613957)) (node (lf 91277957943850287122169894) (lf 136350046027830) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761491) (lf 9298167931624653324364) (lf 1761491) (lf 1761491)) (node (lf 1085498367919390896) (lf 1022438074980466758) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7600842271574514024582) (lf 1116988374160179246) (lf 7969822192339821985828) (lf 7600842271574514024582)) (node (lf 11585104751532957909034) (lf 1144046257351671920) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9150593986187843141784) (lf 139646433263700) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238745) (lf 7010555458514021908492) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10268893333) (lf 1035940073541779532) (lf 8117540271112959230008) (lf 10268893333)) (node (lf 109964384813188) (lf 1035930175722176566) (lf 109964384813188) (lf 109964384813188)) (node (lf 123709622460577) (lf 1022405085738827788) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277089) (lf 8560081961807954444302) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 1117015861816655968) (lf 12013887651) (lf 12013887651)) (node (lf 130306960662733) (lf 927843784531230778) (lf 130306960662733) (lf 130306960662733)) (node (lf 109412288176133264657432618) (lf 1044959918455324698) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3375445) (lf 990895282047385620) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646727) (lf 3539327) (lf 118757591285786) (lf 1646727)) (node (lf 8781505959233624260750) (lf 1008918477321011276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 963883575726997582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007251) (lf 5903597691702104670220) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 123154228576310) (lf 8117360117232259432486) (lf 10805715085)) (node (lf 1564735) (lf 837765194913890350) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 9371954913417183887446) (lf 6241820749) (lf 6241820749)) (node (lf 1711436586065756252) (lf 7231979437793722482700) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 102815008776331) (lf 1080977169327194190) (lf 15570796648) (lf 102815008776331)) (node (lf 1646665) (lf 1117005965339246646) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 1022413881966198798) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 5903633724897170210836) (lf 3309873) (lf 3309873))) (node (node (lf 783718705347707014) (lf 138546787418117) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 43435743043599) (lf 8486466146488078221370) (lf 43435743043599) (lf 43435743043599)) (node (lf 925805) (lf 1022418281489170468) (lf 925805) (lf 925805)) (node (lf 3375457) (lf 8117540251321749930004) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033271307) (lf 123155906297863) (lf 101165807632416) (lf 5033271307)) (node (lf 12550824099) (lf 117658348077140) (lf 12550824099) (lf 12550824099)) (node (lf 14564384919) (lf 9298167932724164952142) (lf 14564384919) (lf 14564384919)) (node (lf 1024117) (lf 7969660049559096819724) (lf 1024117) (lf 1024117))) (node (node (lf 12013723795) (lf 918836583665713157) (lf 104464745218086) (lf 12013723795)) (node (lf 1144019321196232862) (lf 8486430111093989425198) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101190303) (lf 1117015860944076896) (lf 15101190303) (lf 15101190303)) (node (lf 14093884496544902529086) (lf 7010429358823966933006) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279072873855746060) (lf 126452897726548) (lf 7969885260326791331908) (lf 1279072873855746060)) (node (lf 14564270277) (lf 1144031961552699446) (lf 14564270277) (lf 14564270277)) (node (lf 66527500754985) (lf 103364025933844) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391803) (lf 7674566191972782178324) (lf 3391803) (lf 3391803))) (node (node (lf 11342766245) (lf 1135039055815114757) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412365) (lf 9298194943326812946490) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 124807187660848) (lf 8523735143) (lf 8523735143)) (node (lf 3506535) (lf 91269531746326) (lf 3506535) (lf 3506535)))))))
set_option maxRecDepth 524288 in
private def p33733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ec20c806300ce1b1c28184b88e1f1c3c3fdc61104da18f2387c9e100ae0054032870f13ee1a8c30581df0ad91c3e0328057002a155c0f08067002e0f641ab85e5118208540088061017600f447983df83921a5430286d505ce075479290ad07be1c3a3d9c7fb10761eca96cd1670a9e433296bc8210fe102a602080a8882310440d287bb102e1cfa38cc8330e32015295ad2b500a94b563f7883b10954b0696192c10d954b4e3ea872990821ca2968c4b500e94b060a692c090532124414865889570dac255472784ce029c3af87dd0e4d4b3e0778118a59b051408f52cb896a4b2621580748edf20ec3b752c78d0620ae41d882b0cb11d8e42487628fb320cc3ec472190821c82962c6950bfe12341a286ff24a2156a3e8c69b08de1f442ad52c3829e4b060728074a57f039c03a52bd833e0c7a95dc7bf08bd4ae68df876ca56f0b8c5b4471b80aa1c6c3ed52b58e3220cc3dc52b3861a18f2958c04904bd27a64f389e900e94abe06e8074a55b054403a52ab84e209bc03a52a98c22096a196c43f065a0d52953c28104fe494a930c61b24c14a9635386130e094a8e36b82e30fcd49e693c87048f9f20ec3e752a18fd21eda94fc0e900e94a763c887868ee31dc494dc8210ff948ae36b82e324554a66429877d0df31b5437c8651057d4a5e8d38844a52b0b6c8ea52938f4e4a4642487e0a51f0d1c72147af90aa1eba916c54524594a3634a85ff0ded4a2e06d80b8a513173c33484cca50f0d1c2ad51dda3ba0b42942c5ed0dd9478e26c85eb0136478a7b6c16d02ee3db2941c09b066a0ec2940c38b079949fe1c08074a4ab468416b91a304fe49528eac6ef0de219848ea473390821cca93ec71b00a946862e98221044646823bbc8330eed203e40788490f611dee3ee877a8e271c4c3a4527b8bde18ea93cc66705a149de2fc86f6a4eb184431f4811902216fa939c61104ad1c2e3858846a4e31004315526f843a0bb416a526d843a175237ec6d50df949ae0368071036149a630286fc8fcf1a6437d47118e221f9a920c0fd024d48fe2fc923e897717a492044b7896e01c425d52678c0e1b5434c82e70df11b6e36a86db24cb1d54931c6d50d2a17fc37c455f8a8a157a372c67d0dc9498617d8704a4bf15242a681e0901b1c4c40685bea4bb1b8c2df884510aa203292dc7ad0fd21d3a92cc26d06354956140839724a9495e04a816324ab0e54016525387220e340165251a4622162927c54b0a9a00b2926c2ef05b1492e34b86f6a49321343d5c8210f55491e0b082d4a48b13ac921c5f10de10ebe2ef84010712026c1d752418dc2211438988530ded48fe34c86f6a47b18a491dc8471092206a91cd1a9103148de2fc92358daa1be2919c0b5043a0be412d51b3843a096a3bfc2630c551d5691488528e1f15148d942438a8a1dfc3c1870b0e1e1d543fc88110486157c1ef85bea46320ec3fd522f842a098c11f51b1a36216fa916c3470abd1f463fe88210fa1489637f9225047d48ae13e82be8def1b5437b522990aa2112913c8210ead48963ab882110b5488e0ef861703c5488615a80550ef21c6e40b871a839700f40ff81ca84930134100824903bd487e07d80f90cdd027630880a3013a17bc045821f0ba9044e01d8112a12f11dc23e866ea12742448498363212d42461b2836f2121487601d814900e9486e2b2837b241948662a485670ba9072e0da81ca8657013c195838b06a9485e2f785a2a41b01349065215809a080c03a521382ce0b3c908c4cb0ba9043607b81490219483e1c785d4a41b078c01583588907121c241866ea4170ddc1f58434a413428c312909aa40f1524353866ea40b03dc0865203858e059a900c039013947e602691f8a3fb07fc8fe51ff86120c4c1879112a3fb01340da81e2a3f7092400151f983c6005403a4003809a08040f240018012000c000805506921c543cec8410f3947de35091f58c360bd4382470d83921c328f9c2b7057201d28f8c38500e947be8f686e3108a1c4c3be8827057e16ec32c51ed8b5a16cc8f5c65923d30afc8f3c82b10761e028f2c0f502211c3626f83350d02026c2a185550fde1c342dec74b0f5246f42de83b0a3c301a425c4c8b887612442374b97956634a436a8c8b05be2e5c34c86fb10ae1c2c3bf82ef17f609f41798b2704320afa8d3c8550ef9322e5598d29234e05845fd81550daa322c42b870b0efe085c13c82c288674714291442d885a01b421951a7a34e1c4c4298c8aa34f469c5fd8761198209e48f051e387fe0e241d751e18d0a042c14a81c91a31469e36a8c8b10a61c4c42291e11a4e136c8d351e185b60b5416991df8b8e477633086eca3b7026c77351bd8bd646f28dcc5430d0617948dc51d98216117a8ebc2db05de1bb48eac5c705a1474e24885228de70b4c16a86610b8e1bca8e8c72b10661c8a8e7c38f0999322e36a85070a1633a464586970c0a1bda8e6c5f1071e1bcc8e5c65f099947260e491c782163e1a8e2d1a90fbd470e33f85e90db9470642b91bf90921dfa8dec09b046146ee13c82bea37307242aa51b787fe148a8dac6d50c0e08548d9c6f90b7e215c8d8c849101d46be13e82c2a35b09fc0f151ab864e0dd419f51a990aa214a8d3c5e90dc14696388885ca347133433682d6a34313342218445005916861c4834707c1167e2cf80730b41) (ReplayFast.packedGroup 6 0x28a087c03b021d047e025811e8adf15242b7456d8a9215b22b5c5490ad5074601e81d0839b00f40e641cf807a073a19ec03f06790d0601f8340867f00fc19f4343807e0d0a8e1c6d323850fa602483e890a700f4429525f809a497a8d5c03f2355203e40785be8e0f1c1c0074091816e023c04885d4a34b19bc08391a4a35f42148ab852122b546962e885cf012e493a2aec5ff0ab91ede8d287b687d303741f490dca203197433186c6a1bb024405c50a58092013412c50658bca072411650318a86151468e43e387120ffc1f14ff78d2a1a5c6754f979ea208e487f4f85a2024622771d04302d63b22368cfb502d2411a367c6cf0cb61b42750c6c10d7e054a74bcee31f9205d484444418882222a4acc37906fe0cba495c4b325a122960b481751d2d222e258848c90a7017400e81cc908f3a847be817b21111ff60c285408fe3183c20a863e8efb183c20e863e8e1f1e1c3c892ea8dff06340d8405780ce0194030806300ae1fec2c887fd23ee1c3c2f486ff122623944e789e7042e19fc171888a8dff018403280630ff6164403391f904da18443fe857323ee229412b82130ba61bfc429867b0a8617a436981c904f2211c2a9930505c61fbc42a88e910761df4413869510961fc416148538cf6150c2f486d311f227ec13b869d0392154c98287ef10aa20ec3be8827109646bc3f8c6590dc6055421c84cf09991bfe33d85430bd2184436989171252231c0e486950bfe09dc2a993050fe2215441087f710a61d9c2ae828f05361bfa452c67b0bd2184436982df05e6211c436488b8bfe3aa2423c217039209e47cb93048ffb09b4308821d05da47e412b444b8a8a180c34e8ff687bf1384469405780ae4c1c387844b0cfe17a41ef88b31226279c10a82e51f090f7e387844b00ae4c1c0e483df0ffa229446182e326111ff63fe884687bf1c3c225805711424c1c1ef8847807a072486647fd85c20b9c4944757a522211a1efc8c705ca23e202bc05700ca0054387844b1116077c97b82df0da617a41ef88b31226273c10a91bb0a8a075434e86030f06090c41089590eae1ff4307823f260615721efc70f0896222c13b82df0da607241ef88a5042e0afc3be8855261a22aa1efc70f0896222c0e48543002a00442f4867f00ae01940ef92f705be1b4c0308039002e00f401f8067042a40c48dd877d10aa1fac3a48845260a155411886e30b96183430784cf074e02ec1ab83d5127a24ac1ef894ca063072497b803d25c2245a7fbc1d50ab93e163038ea98da64a6246fc13524411c4e389877c9117112c16f86d30cfe231c47288a1237617843be8855108a1b8c27184cf2622237a225c05700ca00540ef92f711164c1c989805700ca00540ef8ea900ae019400a81df007600e401e844b1166273c17381d5215243c475b8f9504520a2c86e830d21c9112e2f481c904ee19fc34c805700ca00540ef803d26120b9c225828f053642c2225c5430da61d9c3b588210f221fc442888310aaa1b8c32c844b11553aa601d8039007a230c4f389fb0392075485490a71f0a3aa444e816f02ea40c48328181061e3fdc14e90a4a627239445085e103920854989822d1142015c032801503be00f4984823721614c4e36987510f2221448e15311a5f6232a984c03d2199222e98482ef110a019400a805703be4bdc0e4888aa61f150c3f587610aa60a3c2b982a90d914c3633d85e10a861b4c3f58761108a155414a84590dc5222e177803b007200f4431888b03aa429c7c28ea9060a05d4832530b8cf6178436ec6d30db94c261778866a5ef152497b53078d4242aa982c5430fd61d242a9822d260715cc980c2610c793fe685d8ff9053e429a97fc7670e9b20843a652fda18a3f0c145912aa5f700e401f842307ad4be60b78dac91bf136c46f46df8da61b7a8ddc21923754bde2c886a313614bd67c192f39d4e05bc81752f18392431220cc60f083218fa974c59125b7182c31e52998dba48a691492988f6b20843da5027a5b63a7c0b79026a5b705a40ba8e90a20344042ac91808e1f1c3c2c889f70ae6278496d861104da47dc50781c90bfe1a5436a85e50a861a0c2a987eb0fde1fc442a883b10421df43fb874b0ece4ba42ae81d304ae084c10e892304f20b0c977c23102de0a52976c6d704320b8415f52eb90be498a974c2ed11e6248c973c21724554b9614792e38fe220843b352dba5b6019402b870f0b2200540f088c113ee00f447992e183aa42c296fc22d25bb1fbc41d874aa5b707244f051e98b9a18fa8f3d2270f0544b67e2828b225943b68f386588ea721543a950e783923782387c70f007a37a4387803f13c238e42a78e5c83d707ac6fc50ab8c1a1c127cbc8550efa0afa387c70f11e50f7e10a85e507bd1c3e38789910ce2196c4f08057002a01943fd81df136227dc44c8f97141e3e6e30682f70e093e5e3fd88c103aa015c032801503be09dc36a86990c0e0b9c7cb82a30ee61e4442f86f69f2f00ec01e803f1f3642ac1458f969f37150c01d803d1f3642a47c282ef089a248c32c821923d13e6e2a7828b1f353c9601e803f214a43b42a790e69363182c2b6470f8e1e283c350860d0d9218f418387048e1f1c3c4b1860f0c760ff420c8415138a252c792868b0d461a944fb89b10bfe1bdc42988550fbe2644856c4d123a53c9638789630c1e)) (q (ReplayFast.packedGroup 6 0x19e43428cd0a69b19fc9a6485586ea21529f4c7ef10b14f9e19f83cca7cb00fc01c83d08f63052c08947a78f621e9c8f153e38e1a338a9f0c14f097201b40d853df8eaa1b829eec09b02fd09ee13d81c305294f6e14082d6a7b3124408593d78876117a9eac0df01454f4e0a08124a7a3036405e53cf8c2a17529e6c0d701454f2e3039234a7931d9414853c78b8e0b5a9e2c10b05214f0e13b937ea7830ffc618455d87fe478c2ae87af0f494efe0fb927ca4c30bec10e92610cce0b629dec6730dbd4eee16982d50cce173438253998bc64e629dcc21d05b14ede0858460a76749f49d953b5839233f29d9c7db094d4ec69d78ca3093a33ba9d7c499092233229d6c6870d8d4eae2f386e0a75303f409053a797860ffc5d953a58d1a4e529d1c069021d20c6303883086a7185435583530ad54e860e486830aa54e7e13b882aa73b181c37e53678cfa1b7a93cc2f105b64d9c93c86eca73707241475399866a15529cbc2cb0cdd4e5637187550df54e4e3e08856a7231aac33747cd8f821f329c7c08500594e363518570a7174c1412d538984ee19fc9bf4471892611c29c3c49308b54e162f4822c99d31a7434f8ce8a70704fc08f53818d3a075422587718ee20a8a9bfc5450d3a20aa9bec22305a94dee2b9856c878b0f142ea53798cfe1b7a9bbc7ef0d6916b62d686e2a6eb1c7c422537380e601bc26052bd84c20aa495e5371828a04929b7c0df07a14db63b58658a6d7080c0f2536980d601bc0d852798b82171c93c53678cb6198438285cd05a14d960a681b100d60aea9b1c5b50ded4d860348436a6bf050408f52b58eae1492143c7c30fde20ac22f82870d69103e95a840ea6bb215c9adc70b0dc54d662f0867b0dc54d5e0449200a63f0bb498f47df8fc21f7c38591a926ab1b8c2d586f6a6a7130c33753518eaa1b729a7c6170ad54d3608584610dc61f1c427534b864e0d529a4d213109d4d1e275930ca68b184c3538379070e15aa9a1c6130d4e15c42b582050b514d0625985970d8d02be10f80af04b54cfe17a92a4a67b426c84a83dd1e454cee10281dea67306f40ef5337866e1e3c02a5335a13e42542358ff4a667023405b53318d0e47bc1c386caa65f1c2c41b532d81fa4cae0a1811ea65300a41ab53278422168a992c2110b4d4c8e12d825d0436078a990c149021d4c7e10e82d0a63b0a0c0118166a637072441d5319a43e043a98bd0a3213e1abc83f475f8e2e1d7c13351bb8bc646ea98ad01108d645da989c335230d4c463948708a61f139c375530d8be21baa984c08d01714c16135826900e94c0e26b92fb8bce1b8a967c5f109d21baa965c6a923e94b161ff855ca50f037405e522f8be21bb2912c0e70361484e3888522a3a7134c8e95203840e07428f7c6870d9147b610785a28db717a436d51bb866a15428d8c4990d61229610381cc9117036c05e4855864e0d62424d1b10ff1210e09c92209083124c358483b8d064c3a41cc6d52589090e30482429067065c9094727818e1c9a418c6d5244912ee36984ba905f1b4c8f74091809202423e8c5450fa120b621492ca813b00e404e45af8b5e47b22d0c69b250d157630085a0888315142ae411d823a1102413c1771149208636b91ba903f010c96748178d4a222a403c5fd245d1f9e36a87e6900b021c90145518a8615422adc5450ab50ce601b8338866f00dc19b433b806e0cea08cc0430231046e021811a822f010c08b40a78082029a055c041015502b602080ac83b301140ec41db808a076a0ebc04503ad0d2e023834a869b011c1a64349808e0d2237dc6d50df51e9e42487a68f8321243e047ed90921fb238fc8550e3d1fde42a87f68f9721543e54797902e1e5a3a2c8170e891fa640b88068ebb205c3ae4725902e1c923ddc8170f751e8640b87a08f2320cc402474390661d0a395c8330e551dce3c887728ed71e443b547518f221d423e9c7e90fa51f1e3f487c68f5b1fa43d647398fd21ce2408c8211021202e410881e8fdf20ec41c476590761d923e1c83b0f851e6e41d87ee8f1f1e3c3cd48098f1e202a3dec78f0f791e8e3c787a28fbb1f74404478d8fba1e323afc7dd0ebd1d1e3ee8746801f210c007479590861e5239ac8430e691c1e42087068f1321043c4474190821d0232cc8310cb120564178658902720b432c471f904e19622dfc8150b7d1c7640985be80ab1c7c02a47178e3a015238ac71700a91c2638a8054801f1c2400747878f0e1e44975c85f246949a636a9268857f1b5c15f42c18dae0b02161c6d705851b8e36986e28dc31b4c37045538a86154a2aac5430aa91c362f5870ca1bb012486e49598a962562966c04b25994a2e024928a936315244d847f18bde1fc2970c5ef25f50cb6027832ca447013491152d181c24802919c61d246549060259240a5331814925410d8076043290dc2052435481601d9204a523021c90041df809a077a0f0c04d03c1078e02681e283cf01340f34359809e0d621aec04f06b90d5e027835686ab013c1aa435b809e0d6a0f2c04d03c946b602691aca39b13a48e640a1807202820e0c54d03810cbe2a5832e822300ec08840bb809202ea05fc049017d15c62a48570a3cb00ec8f2412180960482091c04b0245049e0258126824b012c09240bd809202f205bc049016d02e602480b8813f00e404f40a38072) (ReplayFast.packedGroup 6 0xd2aa90c03901be01d23cfc36106460d2419b87950f3d547e33986dca7530ca41a04247848e093c2ea423383264ea2115c22b0b6608ca090c53103610406242810102410fce1f990dcaa3b0d6c1ae806d004a02eaa8dc14b021d54661fb8354a3c301b48f0551787ee4c227aec0d11eb9545621a842f2a2717bc1ea5511811e091c05d51f181d247c2a87c24b03c2008c05d550d8102029aa85c46b1b5154266dd85211b71541e6c08e10aa0b03146b355039ae604dc6e954f78af632da6f3c12b01de045a627c575189d07aea7b81eb1bcd540609d81331b1953fe06b8085016d351e6da816b1a8d53f62a688a4a9f7052c2604de181aa031c6b34d819b020a2c6f054f98782027aa7bc1f703e2376aa7acd8102d236d2a79c0cb01a6352aa78c3c7068153be00c8059013d53b604280ba9c1b53b470681ed1bf153b60fd81f11bd5531e1bc94c6a9d736342908d88a9d337440b48db8a9cf18e499354e5828e044a661ccbb0aea330a60fcc25184215dc60f54e382324b4c25254e181ee0442a6fc0c324f9537639080a6a9b7153410454d9a34e1d82a6bc021013d1c9e02282390e4d37362a78dcca9ab04b408c54d38cc619a42a4854b091a0fac1ab54d19cba39543578e1ea99f1534a66c20b0399532e71c84571ca953262a5833ea98f15242a5847b06b1531672a8e4d0a423762a61c3bb29830df419e54bf853e36624e0c03b138138766f38d9305163872a5ec149022552e62a4805f00ba168a6c8d4b91a9e05d46c854b982ee05e469c4e179bbe153c70b49dd9cae05b44ee543383c6095aa14c0e328513d7638c94329eab038c2174209841207327a2c85924c53cbe341854f051d27766df8e5702ee05e46c98d51138303dc043924e935b15244cec07100de168a4bbc50d15451e5e07484348e3717e434692348903010c2408f0e8ad31c6c25245678b82171c12d4481808e3d54244848089ff1e5c3ed44818902011479b80471eaa486c7ae85691eb213fc03880730246009c07a856703c513fe2b48f59008e3d540228f3724363d744bb8123024e04fc0a18f071e8a1b3c357898b135a115c2488f53138213fc9a549778902011c7aa8029004e03d41ac85679e0e011c7aa80451e6e159c32d91ab296e3d4c79784570a9e25da2b4c0471eaa011479b8481028a0de409184bd01ea1b0c7838f4503960a2c7974481808a3cdc0238f551ad626740a2848106f2048c014943f0ad20d624cec0471eaa12247ac80451e6e011c7aa899d0aca15a4a5c89dd1eb950ce39e81a493bb35aca1f80451e6e011c7aa94331e8a1abc4c5812300e204fc78384571ea60c9c19f499d9eb2011479b80471eaa21547a994bd23fa486c7978f5d0a9e25dc4ce849313b952f690d94bd02861b3aa5ec1232436009c36794bb8406078aa5cc5650ad21b1aa5bc1cd0396082c2b654b584fe0884168533b8ae24cec2b554b3a0663aac0b78f86a96305949be54af82964812a28c67528a151de3509476a95b039c074831aa6df039c9b754ab8bde109c06f83d2a667036499954a98c6e18c42ea54a78c820c4c36754a5a3e601d42ce86cea9471a6491a54a184120742a4fc60b0b2218eaa4ec60d28ed526e2f49499a6a21bdaa4bd4970d9e12cc25a8643a556190632185c10c81525e2158533085247cc36754958bde108c31d45a18a8a1682a49c6872509524624c82af2281523e33684c30992468416c47e3a6ee1f8aa46c6e3265e1ac2a45c2770d3e1c7aa44c02703bd521e34392cea90b050c0925483909a202c313548187120f82a3fc5810d6151f604382d4a8f7058416954798c3251de1788704a8eb513c2a954738ec620daa38d2350b720afaa37c7650fde20ac14884490d6951b6355856aa8d720343a454698f5a1fcaa33c20b03a151961c08342a8c709dc38f5461a6421b2aa2fc76f022a0a92a2ec2a9091e1b2aa2dc3470fa151662fc85dd080e189aa2bc217057d51562b9945384c218a29fed3fd10b151462c08550a89f1fb441b48258ea22092a26c67f0db948e691c86f6a897052c25c5449887e19ba682c2e315951b9626986e490032e5c6824773889607544008773054d4ce62cc93390ae1511e2ce805700e9511635f86b90cdd510e90f9434a883048ca1fc10101fe19baa1ec08501ae4802a1dc1dd0c2e095a9c6c5c10b960f421ebc5a3271a16a21e7c3d70b8a0f3aa1cc3cb07721752a1bc27f04420b5aa1ac147021d50ce0a18203057550c627482dc8c5b0e1421b86330c5a1752a17c3810bde0cf2398c7a30e6150b622b8323066d50ae0748436897f01a425f5429878210daa13c0e30869509608b800b03ad508e1bd835aa84317042e583d2a83f053c25f541d80e601ac21a541b8aea0ce2a0cc6c50b4d4b3607e92cca47b176c91e541786ce1c62a0ac3b507861752a09c211070e1b142d45411a536204aa07c1030cdd50361058027039907fe0ff81dea8171b1415d5409810e027a055c0790155501e04280d701711be68d491a70df150163268655280748d4a00d1c1057d48f691e86e2a7ff19f426986dea4ff00fc93f53fd8fde1aca9fdc6b50e3e20d29fcd2d50aa14fde32882bea0eb031c0629074a7eb020405453f381a6032478e53f1806600dc01a8f8aa7df0dbc7244e3d9c7a37d42ac8e508b1f1c5c3ee858ea7db17a433e86dca7d7))) (q (q (ReplayFast.packedGroup 6 0x3ea4820816f1d8d0ede1db83c90ba958060ea876cabff54a404f55fd8e3e1faaafdc0e1014541162e085cb07993d9e1bf833e9d2f41147b381771d2d57e62fe8628abef1a8c2b65023805204427bbd52925a13a5e7b381712045211e74b884702ee05e473c4f679ece05b47bb50798d22124c35a5045a0f23ea40b490409da33ecc822816f1da157d610181e0abe7038c94855f18fee2062af7c25704aa1874984513f8af6347a89dd13f1f66115c89d55ed8cda0b2c26647d38bbe08ba23ac69f0a8a0d1ca97881505421f4c23a55eb843a0be416c55e9810e0282a2ac61704ae51542b655e784c21902af2c5e10cf6154a4bfc54912fe493aaf1c21520c957862f185430392085440687492379577e35087048ee307543b895dd8aee112aaedc6830b0256d2a35c263042a51ac117544f8bca1a0c2c095b5289e4e82aecc09b1d5551f6050808928f9575e10a8263238641943a88850a6a34d4491a52c988524b22aead44d252e2082ae9c5750895574613c9456ab8f09e410b82bf0f061e043a687650d060724832828f04c20aa418b54f78b0253daadac2af0d261acaa97c5452a5d511e2cd94469073151441c535d8bb64d7219bc36b066d54b61b0952ca673199c99c47878d321e1a27fc36509fd501609e95b4938f1a344e3538381ea4e0a3b9c69d0ee516d62da9404ab6f184cae354a38bf2528aac3c1432b6d4afe02592beaad70f04ac35533819255aaa91c0c92a450d2e1b6834a87cf0e54a9943b5876a0f9a090c1850241543e06d950ea85b0d94a165419842250629a0c6a3268156be1bd95aeaa4f14cca93540b8422502aae7c381067955561029554aa6314fca9854518bb25142a8bc1952a2d168630085a08157030c0555075819241d29f9c0d527e5110634a8440823b1a9408e481f8256207aa6ec0c704ce53743ac55cd828e4812a88c0db2a2112060208480a9db035ca7655cb86fe53229a5c3752695572630e80b504bd1e1e17187872455571e353933aa6bb4d74a5155c58bca32aaae1c4e90de157062d585b3280556fe1e0863eab7b0e1c26052ad8cca1332106c20d255913fe098832308d60cec27f84a68edb20a43b682a2ab77038c05155b986ee0fac1ad55b785761a9409155b58d5e0ad2ad9c6ab0add56c602181310e3156be2b28356ab5b03741f895ab832a4c22ad4c61d07f5569e09e8718ab4b556c08755a381c24a42ad0c0e3078250229a1d3430b3d567e00f833eaadf052cab7810ea3e3083c8f84095812a024c2ea559d81d2083c31c8272ab37039c21b41ff836a07faaccc3f12b2f037421755958c1e0e2caacc5ef0ba94afe0a092bea57309f415392b9057d0cdeaac8336ab271aa48554247848e024606d809087570e241d5523ba47618aaac8c687268d562e32f86650d9555761bb8356897f4fd4079955c84bb01b425f425584ba173412a5575835655d4ac58a80ab1f217c37e558d899a10fc28b558baaea06acac4c4e11549561e1e18087251254a2ac2c5910d9d55d626a9574ab0749dc8e28528ab0303649844233820208cc266557589b655d2abec26d255155ee0a3810f240a03ec266557583562a2aa99c0250052110c228c16709990cb606f929083570cb40d58450a88717a436e41ab8356141c286850b09c2327c6308cb50d2e49fe30285e90cfe52624e3c6732931271627184e1183911460d581a7099e271465989c709be30fc1c7818f0a0e55e466e865f087219943349443030a1434285948f1a2e31fc5f8860508a2123c25c957506f20e1c2e085ef0ad6343c680957b1a11114634b8b890daa09f4171923510b249fc6c28fc708a220aa93fc17108a6414a196c4cf09b2136c26a832d184d11be90083ce865b0e3cabc86650872141c653818f132a26440d581a703520634286850b291e334c6338bd70d2e1814abe927f00ea0cb42378573041e08145b782e3246a216c42b929b237e16844108cc52a662c32237c6970cca10e40cf957f199e126494c885910ba1f3c388846f0a520d1c2028cc51996182c2b5527f8d2e1b5421c8995034e06a40399581199617bc21083cd24fe32f4abf8543199e19d494c8859105609f45b755818c0a1a5c0cf9277080a216c42e929b0e2214a424c8ccf2afe15cc2cb85a1198955fe332865f0d8d55f6653848f097255d41bc83870b8217bc2b58ccb197a3314abdc3470aea1f42abcc185099955de8d49298aaeb12e41c1837f0799503e93e87db09510416082940eaae70db493e5571806e0da493e556f8036004c0a5838300e955b61bc8074aad70204a9155698d4a4782ab3c18b036155961fb818d280d558e3d18054a9f3038ca7c5561829e1302aafc731069955768e88116aab70084900555989fe1292a05c1512815555e0f192230ad555562b281e2aaa70e0419f555186f60d62aa7c3c7013d55360a886c5070e12f2aa5c0df013d552606f9200aa8f0c9c1ba833caa8b0dfc25c554386c60d22aa0c21100e954fe09781fd022e0ad43bd872eaa7b01e406180a8aa770de41aa489d913e227403a5417808e505aa9cc011003201d2a9bc193259954d6034806d098154ce30b825caa630e0c073842e87cf14dc1f38f54aa5f20a43fc855eaa5b011c1919336aa5708442d255298112022c2ea55278706051423f84b8aa4b08f4053552387ba02a21a5c3230ab2) (ReplayFast.packedGroup 6 0x5b8c06e8a4b016a10bc1c784e9032a086a898c06b01624c8a3b8cb3b04ee0abc349877117d120de59d93950bda09dc15786d50d2619dc356860b2d2212dc5ed843b092638bc89888290eda20dc0e986b70ae618f42b6830d0cb64a129cad3952dba5ba4b6f96f18a1a28dab6fd6e92dbe5bc42868aa4ade31434547843b2dde212c238c7cf0fde41e414e8470addf19dcb4b56eda54a14242868a9f151e29c421d96eb8c0211d2b74d6df0cee5ba45c48b73171628dcb4b884523524a642858b5aadd31ab4b6f84b70dae19dc349827d05c6345c66f843b0926394c41596e590964fb2b6fc5052dbe5b862838a36adbf0b8c2d956ddadbe5b7293dc41524f55b7e2868a4aadbb2fc45f9969117b64fb452596db908a46a494c850b17794bee97d875525315a462838a4aa72b1ab4b6e93950a0a12dcb4885052db54e56b6e93952dc25b6e9ad96dea6bb13849ae5395adba19dc9ca8b891716138436f9265108a16ac8d4871b17094e56b6e939504fa1a4c33b9697108a46a48d394710b6549965c48b8b17064994b4b568fad1e5a5a9cac50715494d6e13e96da8b5719dc2d58b8b2d2e1a3442291a9246a18142818b5a8b5719dc34985ab0b67141c55345ab84fa4e54b3b85b30b565a3c37145b3a46a1e1c42b85b326b54e563058549241e084c27087870b564e52b6ec67717e21384b728beb2dd22fcc28296dcadd31b6c5f856e596764a945f996e52dcf21148d487e6adcb4fb45f856e384aa081499156e18d5a5b829aec5f926b95b8625b9690adab19dcb6a5691ad222dcab6fc6ad19ba12dcb4856dd8d5a12dcb488bda888f19dc2c08446adb7085c9f69297057d5b66a70811105020b4ab6bc6d7042e41061c49040adab10ec2498e2f10555b4e10281e4ada31a3493b56cf85a652d4a7096b0ad9b179438e56cb84da1fc2b64c5490b3e3972b63c5d904c64e8496ed2dd20c9552e043954aad8b09e414a56c384c25b06154831cad7f042c13c96bd83924e84b5dd2e305295ae62498fbcad6f1c345d656b584da18443fd863f2aa6109c04e83d4ac73183c20a91abac7246ac1e656b384f2085c0e482c329b20a52af3c09b066a179496b87ab0e9a46ec1d9903d0ae60ff4af356b1839e3e1e0e48f86ad5f13a4b3a527584da49d2b56d4e506395aae3488552ad5305a47f0540385ca181c10c9402a57702540b345538cee10ec249871f25750a162c085d90d1a19dc42d88592d4e4b5c3f78553050a1aca3ddc7bb08195a9e2c085430d1a1b5433b885b10b24b5c3f7844710555a962e9825a902709e410b868d0daa150c2f281c91026196496b874d0ed64a749d0906504620a3c15f85870b0a033415982e50ebd5a8e2f686f0ad43469c3f5569f8c0a48d2b4ec60907122032b4dce2f23d5587e22f961f05215a661368254ad2f138436f56958bd2271ab49c84b0f86117ab48c49322ed128633b84a105661ad2b47c8452352469ca3856178a8a585ab46c57727415a2e2ff855ead13160467d544d84f24dd4a26550f8402543ab43c0d901715a1626e92faacd71ab425b84ed185659ac61f5683a2b6457c357912aad030284af4808b099959fe2828b8aacfb56ecafd863eacf71aa4337566b938a59aab3cc5ed0dd559de4e284df187d59d6620870d1a0559ce11285d4ace3589c3c0566fac4e212ab36d46506860df431d566b89264672b34cfe3233a115c8c35667905609f4b28566582c257aab31c6d52cc5110e36b91bf0885086e944821b099958e620a96392c012bf63038afc8b771e042dd56638b6a1964415929d0b772164a3845b58b7616d2b30c10b1fc5597e2fc89c695fb181457e565d8c2249b2b2dd15b229e115c7e156598c3649b20b2c16502c6493ab2bd143297a3f8ab2ad0a11fc605d477b5653a73e2e22b28d39f1675593e7d7884aa4e309f4938564d88420cfab19c2cd0ba9110eb1988288437110c222821b0ba94f96033803f00720184a8a93e4ac0317bc20a9600ac9710541c583d0ac930df41a14835906a518e3499462ac8f184c2b5564586fe0d0ab21c3472a5d44ee21d913aac8310ec238563f871e0f4ab1ec6b1089e15424d8c1d3136158ee3b58850ac7350f41fd5637aa520282b01c3d32c060f52a28c27d0cfa5142b1ac67d0da6582e21d960aac6716ec32a82bea8a310eca2856318a9e0ce2b17c6a30ad558b6247845eac570e2440854518d3e20ba223c6b1088e5142b14c04d009e15c23a2c1d70e8a1cb2b13c69304ee3ebab12c1d5100d588e019803708c157c6af88628ac171514b0554d780d2535ab10d21f0221587e3e387688437087c10d802cac3b4a6c2d0561b8bca154222dc45b2c331f1c40a56178c022032420c677108141e633b9078a70f10ec9c3561587463f6a420c69110812096412862a9d9b3b3c1d08eccac2701c403785a8ac2313d41f3560f9f3e57ec73b560d8bb21604313478d8f1a1cbab05c69b10555826913880b047e18a40e9937aa8df184c353856ca277124c22f4faf8cee51ba7d4cfaf1f5244eab03c21b03ba0702b02c0250052059a238c69108e1580e20f833eac030e2c1e9520f8bde483a9cfc693273d49c62a29600a07b026c2f5822e9d7f3e8481e816f1d7d44e67df8ed902ea420a820c5eb10213ec60bd90829f5f44ec229845922713ea67d7844f1f613b1e2fd92708793)) (q (ReplayFast.packedGroup 6 0x5a8c5c28b810bf20a1437b4cfd8b6619dc270810b0dbe212c3e1883f2dc22dca41fc677227516ce04985b324f233f4157867704ee042c148876b107e41e42828cdc99fb5b94470c67711c11b6e2ed86e28b6733f413b82af01261b6c16d86772db2042c6c182911afe1d84a31843b0b66337a85ec06904e533f636d8093217a0b6cb6c9375012652d40e78cfd22ce513c58c516785ce459a9bac09305b642f4937816127214bae08582af0521459e0858fb699fb472467e50bd85b617b494291dd0cc2087485e82e7229142f658c810b2d9d33562a1937526b12c46140816305a5243e2f4935090fb42f437046dba2ce1b5466a86db2cee13b458882e722f11b6e8b38cd50daa1a4c0498677071e243c9c881610a0e21f426786db099a0b9c35b84391c664e7c42c490fa2ce3354487850725d54f260858fcc99ab024c10e93c919aa59dc276952b2722141cb32966b2bda026c1cb80a11ded54ae136861104ae096c89281cb279a43641148ef699ab024c9e486930cee0e3c66a93912cca57b428584cf27ca1bdc42b870b0dbe34041428d0ea7cb17e43028c7aa793024c93794e1279259dc2769660a793024c937816119aa4e429cac14d036133561368cd4a7232a84a278a9ca5d71a4c33b8a1f0d6e2164470c2af04ee23828b3c6771a2e458e27082af04ee4de408590bda792212a487c693012621f426796770db6458c2f7838f0d6e57b442d9639217a4a6c9f28161121e0b64266860b23421994b14487d8daa1a4c33b8b1105ce1adc43e885910ae1c2c9bc8cdd0876594a8b1c38f0126133c85e816105a619b426650bd871e17bcb1c851699ab17bc1c78cd49c5f1b4c157962699ab087430890a504ae59742a685490cd6078c16c806502c926c635589b096232c645888543055e59ba588cb1f26b22c62487c6db09c23404aee8d088db7138458f46b785ce4f2a2ddc2e70db511c657e86f681271adc2dd8b8b0a0a2dcc21d8093170a4a945c1857b0d1e151423886d70cee09e441487f90b4214245ad46b7962211c413e86930b761b5c33b86b71a063354952843b055e042c67d82910a8a4db235bc6b708e209f433b890e96231adc238827d0b7619dc2828d03121f17642c088128d6f16ec0498d110a1a2a822ddc5bb0d6e2e02486c43f2721204e08596bc8d6f16ec0498b85050a5b422ddc4710b6b0abc171827d0d1a1b5c2dd85b52c4d154e42b91bf25cd11d6ab1954285835a9c38d40938582024c9ca84710dae19dc23a86b7169a2e0cb3f84df04f215143478b730216154a35bc47104fa1a4c33b9395058211d436b96752b265bb435b4475a59e11d432d90aa8583024c238867705822e0c13c810b170215dc2f296bc85831a3423882e305821ade23886ad10264e52160c6ad0d6e12dc23882e304fa1a3404993950dae0e3c27492cf0cbe13340aa82c10f024a74b6a885f19ae17fc91a48e18eca4f1243fc2170f0d1ade9ca84710d1a1adc17186ad1027024c40982af04fa21fc67d8b1911bb57440ea87810ede0a8a43fc2af0dae150cb3895d0902717b413686110ff6243431f83850b4a54ac9b4831c8d6f10fc171827d0bda0e3c2748507259e140c266865d02aa0f9c16096b5253a2bf49754093a72a4a9435b8b8b0d26182c2f684710cee1ab404984b719be10ec2498475188209f436b8d032cda150c19a871f22c61fac17091bb164215cc3fd4475871e13a4967865f1a0613340aa810b2d65024e9528475012659d235bc471272a1adc33b887f16e610ec46e88e10c42204c5c0487f84f21a34356847528062b32049c43f0a0e024a43ec6ad096e150c717849319a91f4642c92348d6f1f443058549272a17b435b83930baa084c43e86ad096e11c4171827d0d1a4e542f686d72cda243c3c096d510fd243e915847090ff30ac66a833522cd21f627487f12c0209c49ab46b78fa24e542f6847110fe1ab435b826d05c609f4346887d0876500c588487d8d5a12dc13e86d70cee21f466a8b1909260864b4d487d84fa21f243fc6ad0fa212dc23882e304fa1a3430585490dae483c109922b0f024a74b6a885f2d3e31aa3e8c5070fa121f636b85430cb24a74ae847d1887e1f4423882e3272a17b431086ad0a06024c35b826f03a221f4329887f18f20abcae381c9061a42f243fc2e30d1a297c50f85eb071246d243ec67710fe21f44098a9c8d6f182c31e863f0b26165435b842e8127182c2a4838f09d2483c2668093044a20de01381668fa34e5435684758bda09b4305863f0ff6165435b85070bda1fec2c9860b04da18fc2818475085d1ade03480e705760c7223ac5490bda0e3c27483e72d6911c623892a517d611d45f6850517b6124c21d85f70af61f441a38509177911d69ca8471167619dc85595930cb62f6cb3c843b09260abc13b84cf0216587a238cb3b272a19dc5f988370d6e5a445ed843b08e22fac2ff8b3b05ce2b7452586d504da24343f88bbd04ee11d2486c5ed04da184431e863f22625b8c1c28835816a10ba35bcb3b17e620dc1738add0daa4e5433b969117b610ec24986b708e32fb421d96d108e2216235bc6170d2617b4136863d0ae62fa41578543106a1ada41bcbf3106e2fb436a871b10b25a4433b86ad096e2f6c21d84931c5e594241bcbf3272a17b4486890f106e2fac3b88add04da18443fd863f070a) (q (ReplayFast.packedGroup 6 0x30061318a2897ff1a349fe96d097fb32e4664857719812feea7b8cc297eb01c403785a30d9d2fae8d4969097bf1a1c9874a4f86f20d624d8c9b1149d2f463af81f903f61aca5e0c3852a8126c64d884f517d526c6b79850717be26c42868c01253221743888bd117630ffc8564b3fa3c2595a570c69724ed26c65d8850717be2f4421d8ae118020bdc26a8bc109225b943e3883d13622cfc5fd4bc1a90e2ffa59fc50717be2ff4348947f17e926c69838b3f13622ff2570d6f523522ffc5d885f10a0e2f7c34b92990dee49dc5e0860717f6105493a8ae0adeb2f4426a850717be2f44248843b0f7e5b9634291d897ff2ffc27a8beb2dea2114b7256f58a1a30042838bdf23524a64b79c50b17815bbe20285db0a461d5c37156ed85ee4c1ab74c68d0ded5b969ff8bd0adc30e149934245840206ec12281dea84b1cac3a19424adbf01e405356dd824a047c352943eadb31a1c37556d5a11e427c22b8f82ad9f0a0416c4e978142028caf495fb27aa0084034810f1d2d16f604d85eb0b795ade1c5841507992126424844aad6b0284af4822305ad5abe01093a2ad4f17bcaf5866b254e5972b4fd379039216ce2d9884aad375794b4bd2d526b111262f78448ad1b1794b46563186da58c27d8c1751f6150160fe9404ad231a5cb4f53998d024e62b45c6952d155a1633e9684ac9717bcb2551bb8d0246ea9d0c5e5274150661c39418850f19e414352e58bca4e840e492e4ad1f17bc31e56778aee3482b36cb1516520d1c58143ab8bc60eaa46ec27d11b959ae1708d82a4b30bcc92c5657870610bab23c6a72c8d499621183d3079e50841c6955329291126211863e850b112414284f32ced38be2798092850b13541424449acd613cc33b968f0ca61124b4b8e2f10951126b13966d2d1e10ec9328cf9093a112404984e7055e595ab47d2652cda19dcb13869304fa1b5c249968f19f23354673568f893a024c157810b09ce595ab3bd265093a124cb3b8092acff39642968e52acef59b4b1384f5153511ce023804308e559d672c882aa5274a4c29143ab866a0eaa389c713237959c6034842eacdf141c562566d89de59ae142849d24c9599e2838abe87570ffc1d554739016594a3f1c7e30a45499633b8693055e4994a3986b4aca717ec2028626901f0e2440752ed84fa4bb2b28c219057d3b1e2ee8ec6ac1b17ec202960cac731264653562b880a18aab13c553254558063029040a9030ffca4055dd87fa148aa71c13129c5576e2f3962aab8719d413e82af039257442d98780ab6b19e4ada547f8cea51faae0c405080e30429a8c42326a1558e2bd85a0aa8754a4900552ba4c6200293dc60f24f551f62028522a5d717b43fd4787842e1e1a932c67704fa4baa35bc60724c90b0613e82e32b821b7416086b6a8db4dd418f47878bf21e1aa31c5c50b9618f2a08c6ab0c2e15b29bac06b00d20aea85ec06f21794d462f79274a4cb18145814249863e092418c490f884619022d5c5452822112a22dc543066a116a132c2651eb9024e33b809305be0a1493285ab05b62cecae8810b04f21e043b2829503922e022d5c28501264d441428b8901260b7c33b8b8b0d1a243c59d85ab16e610ec13c9662921f0b7c1768acd0c0e243a932d265050a459c5c0870d16994d6e10a826320794996142809324ca4d4617b8a36a4cb0a145c48b8b0d1a024c16f926505da2b343039235252f215c38593eca4cb0a1435685ab096e2dcc249915a8b570a145c48b8b0d1a024c16f86770b562e142fc85db26a116ae1428b3b050a2e2404982df0cee16ac93251678be2570a223c7ef0cee150c22347d38432026c13182bf0e261f4a35bd5c126a10b0642285b9234e48aa142c2c10126459c14285f10d6e0bc4b3a51eb8432360a8b3c2c101260a1435b82f105b65abc37846b78582024c16f86b705ee0bcc5f98b211a061b5c2a191eb0a0e337a35bc0930d6e0bfc28291670a862a728b3c09305be287c52586d723d62a3a35bc2c101260bd455342858cee024c16086b7050924362f08d82888f111c41546b785be0bbc17b82f317e62c846818d1704fa08642f084e11b050a161608093050a0bc455345b584ee19dc97542c18d6e09dc2da809305de0b0238dc54912191ade8b385b505b65a8c27482770b6a024c17686930e361adc576870d16311c6e33b88590eca4baa2dac5b50e351dc630b946c8e37024c16f877117da1c6c42c87ef2bb62fa23b8c69301264d6c17992970ee21ada94bc5b515b91dc636a86930cee1ab442c8771096e4dd421d84931ca6599a4d8c2af20f11dc6049935b252e15cc42b91bf10b21dbc17992e70d26024c16f8add0ee20abc13b8beb13620a8a9cfd2cf071e13a432f819709994e46b5b8be8a6eb16d45ed535b8b6a292a94bc67710b21fbcada51678126459c1778aa50d264a5c35b88570e165bba94bd16701260bb41778a1ea2cf4a5c8b380930d260b7c33b935b04fa5a3a9adcadd09c21adc42b870b0dbd4a5e04982f3050b2a9404982df050947ae10c827d0d2619dc21d91eaa2cf16d45f8513b81fe049a6c1c2bf252e1b8a160c09305be2a841608a9c99fb15146854b118b8a13322d9c765051d0a169ad8a4a812716cc0498cfd17120b6c588828509d204440858b4d28fa35fe04d8e76850b024c2d98cfd17120b6c93c8b8b0d1a) (ReplayFast.packedGroup 6 0x370a359d32f0d655e0610281e0a5f34be46b9577f870e3aa26efcdfd1bbe08a46a2577d8a921534137826d03c15dee2e485c30c793866331865d0d9537c66f685591c31376e6ed854f1be15de6663857719a137366e68dc29c0335ec22b8e00aeef37a470782291aa55dd66f48e1f0516365abb9c20524bd5dc62a4976f80da01ac2d157438a92152cba1513f8a9244fc2c085751a5544fe2a4913f1a455db63128e0eaed707246f457698b9e170c2a5837d2ecf0f4c1a057658aee5b22bb1c6cb070e47b2bb0c6630a9219742cf82050d965d7e1c385a2aebb54d4badc38308695c1eb8388dcaeb3042c66656c7842a5b1aba9c3851d515d3e0858cd0ae2f12b49d657158b8e173431e570d999a33442c08cbeae0f024c65a5703ae0640bc0b98ea6ae0705b40bc8e98a2eb45d47c181791d0545d60bb9174ad1712341a2968aa55f0e0c957568ba51a4944b4542a781260a9a8bac17b1d4d45967e4917508ae4592b74d0a1233a14848cc56cd821607247c850d5a24243541148ef0acc71b0c84b563b9aa6365c0ba8dd8a61b4c3477b556d807600e401e8f911d6605d483554b7812625ba988c36d2621528e84281791db951ce28f851d232d51c6b9386b4a80302ec0ce53d38b36167403a530da14205d40b58fe3240a4182661c673198548f602d805f097148b6778905b02de3f72915c6052dd13b3e2f0928d0aea51cc42d4d2f90de34bc02d805f0a0e12e275cc6130d4e58a2698c687261934be27a886e9a2b1644b174cefa6f258ec14a4cc99d723b3c10181de9963141c55e495f92be25740164c93809e55b262aca3f05ce289a5d8c2db245e198416843ab89a20eaa55dcbb10a0e2aea5d8ccb119922ec46978d1510ae1c2c9ff4bb1999233bc6588d3109d2315468a885d0e222ec46494d319962332426a8cef275e146425b919c9a2b34546988cef2532324eb818c929a2b143455d4cdba29a3efc22b9158851f215c8df88590eca216c3a692d70bca085c13c868303924e84915822d051e5cbc14a855506da07ec46f4cb1ae0e23723f3c6030fcd191610b82e50c0e19125f7c21523792c76171945095474f4c18e48258bba17f41318825207925de3d68b1c91bb0a9c4bb8d14854f0a9c5f7970d19621a144bb8d15054e2fbc13c88dd19b6141c55151e786ee0d628e0c26104a93d1634d922c9d8f469c97648dd88761a5cb31482f8d3a237232ad5d123825a42329c2631d8d0ece32986470c9a195441743ad876616c41d64ea98a921692689c1fd2479192eb4292d52731191675486450c965002322d2350c8a3aa2683c2e3294531f6967838f09d2472a36ec5db0db92e1e34c9470963b150c36b82172d991c762a185e307121c723f3c2e125da07548f3823e854f1f9cba9974f054e49bc58e8b871a0e0754a1b81e718fa43c2686d2311e8933fe10882ba8fcf5d4c67f974f054e50dc63e82d305aa199c2e694b703924302110c27f04420b62153c2db1a26470c42291a9054e0bc417697171a290a9e16d8d13238621148d4884b0ede213494d867f0da65d3c63e87e70cce1a2c16c821d163a4f2c68a86a90d4e2e1c66d8d0704ee0754301855f26fe11b415347e785b6344c8e18845235221343f38b1d244e31f4b8a8d15293a4a946868b872c4a341a3f3c2db1a26470c42291a92e9e31f493087e71a290a5e33f93ed0216212c3b28296a4ff075475b4de38392378a3f3c7e7170d48b6300922c98fb2a8c63e850d1a2931f65c397591a2619fc2f4869905ce2c7493f8c7d246609b468685f9293149fe5c3869924fe344abacd2791a2a5d6458e82e7170d5d6616d974f24dd5d5e342810b05294f6e08894e127b55d5627193aaaea70bbc5515751810e00b2ba7c16115455d36b938d15092233daba5c3531469452e7de8459229516161428a4086670ccc2c28550ae93136c6c157478aee1682407c5430bc6203c1f151b18d2246c2ba2c60b26755d0e1bd835681130e3c2f7863f07a20224968442589ca0e3cb8c83d5084a4a42ba0c5ef08465c661c79718ab7f17342f7808925a256fab9fc2152bcd5cf62e983ccab03141c546551f83065602997d32f2a3d5cee2c085fd04c648f2b9cd62716b15cde2b99724ae6b0bcc5245733979a589c5b3573182c2473ab97c231019a08b2b96d72d0a4e0344065822eae5b0354067822eae57026c77b5729978e589c5b05727893a024a208c13b01a61042b1ec5e10d1a15dc946885b10b2215c96b87ef0e1658f49ac57258c165252b91c6050c0e2b5ab90d62714815c7eb138b6eae3b17e43038b0aa7d31a34b6893e928fd5c6e26d93588dfb1d5437e53d789224f5aaf3c4dd27da579c426571989ca0f32b8bcb1d2e2b499c5c34ae58a621332568cad105c62b92b89c4e109c63092b88c699147d4fde37e86fb0b724fda3f0c5710b491f063e087e0ae1f169432050ed8daa09f4876922aae1b0b8c5c3570b8aea2ad2b84c49119e95c1e27a8abaae0b13849ac57038a162aea8e9c5f90df91b9620286e50eae474ab80c4dd23764b5437156ff84e60c72b7ec69905815bee308920eadf3176c37256f787a213b2b7ac6350ba948a6303821905ca48a49f656f3808e0114b45547b85de51eaaa0c2e7167953de9979684a91b17bcb2e53fd8c361c12987c4e5239d42b623f84b699871a3c2ed857b2919))))) (q (q (q (ReplayFast.packedGroup 6 0x198c32e97610d9123ee2bb85751575084668f86c883230124026825e827f084470f8191027e0a6c2a4854d2dc204fc16f82111662397447bc5c90ba2152468f825704da358c2cf482d854236820c8cb950322179447d882d04c2170c32e86ed05b636bc5a293a1042e4b7a0c8c19115a620b45d2821504c215245ce8b950422198c32e81c920ca1d2c3cd95e52d1a15cc47b4191905a09b441682111ac6064247dc549173a2e5410886630cba15cc2bb88f78d922e8a416c13f05be15242a6882d03ce539c569482d842204fc16f86630b9217442e1865d04ae347c364863d032104fe09f8b950422198c32e8d971b461b242b98db5105a0b6cbc88b44905b04fc6cb8da30422198c32e86cb0d9215245ce88f911fa2e542e485c3174a178433d88f70c7e16744168b8b16c62d5447d87f90e162dc426986e296c7198c32e82110d922e545d2867b0bc215ccb808b7091f715cc47e8415084e2d8ca2385a109622dfa47bc13f172a19ec2f08d971b46198c32e82110d921b2c1c385730d5a152447b88fb0b86152c5d085a303d2370c6e28ddd17162dc4aa997012e322d526eece0f1c3e376472680d1027210249104dc58a922e742fb8b950bc215cc1fe94832615370e09f8d971b4636d41828e349b6b198c32e82110d921b2c1c388fd172a170c2a486ed063e053c6e18db50b45370e2e485c30c7e039ca234db58416439a6d1c549027e2e745ca8ba30aee5b2409f8d970b92170cbbd863f2ea6082c6d14daf83922e526d1d76b1729365e6cb8e2c832315245ce8b952eca2e8a09fc13f0322365e1818e349ac7198c2a4865d2ec61b22573c5490a9a08040f149fd93fa01345734d2b9b2e3722573c5c90ba20be495889fd8cd627f20c8cae71a562b9c176819105ba04fa695cb310b92174412b8d1f1c612cc610886630b8619742b987fb0d9244fa595c2171b052b9e695819116622c9433d8ae71642136c36f884d25ae17242e193a10ae618f45954ae79a5613d451541918322084470f41919c6a04fc16d813f1a5609dc1578ae706060c14179819095cf08443318b2515ce2cbcbc8857323dd06462a681cf0b92174417f81910ae6347c12c943d265e358c5fc86830bca0724b5e81751a81358ebc88ab09a3f15242a68253840a078a0c8c2110cc6170c32e86c90ff6301c691913f2f2104fe6958d1f027e38820c4c19b270504fe1088e110a921534155813f1bde078c0f3825323f647f403782051ac637fca838e29031248146da4189810253742ba82f3156104fe1088e110a9a0a7c6d18191031201bc09f81cd1b0106461088e110a9215342a580f51b02533c0e68e2900e615646fa8e228313047c0c881891b96043ca7a4d97a97e371268fc5491a3e15340e790e69a5715242a6823503ce37ec6958d970a9215340ea8d1f1bc60bbc96682c7060a073c0e48ddd1b8636bc11c816b1ab650f46a052cd846a08442e8866b063e0b5c9998dff0472358a695cd97046a084433185d10cd6152432e94c303aa378c177830305ae384414f82af1a561b2c9668da2a98715242a696e09b2f365c2a4854d046a079ca618dfa9bc7152468f854d039e378a6cbcd9704fa59443c1929b08965d0ab3bc67b2ced5d0e2a497911a3d5b860f38dfaacef1784ba44d978a92153411a81e71bf6198c32e82110ae61b2411a85491a560a146cb54c39362075457342119c5a084472e8e3729860c04186821125662caca73cdfb2f3e38d2595c54916562cb42ba8b249a5734ac5d181d5165d530e2e485d1061a0c0412b53ef8a9619749a38340a43b48746e7513fa27e152455d96771a514a3e947837306e23912947d3ef1ca1493e2a594c2a43b37142ac8dd69aeb35d472e4e378a921534a5d4e018a92152c6fac3590a060d5a6f2cde5196a138468b4de589b613546694d9d9c6e153c6f24d978a925de465f4d759bf6156472149fdabd6057e0ae815f249d26de340978292d3380470542118a9238b4bcb86c504224c9c1c296e1061e26b40898541098e37646cb81691b810846bcb86c50b86197410894e712d20ae413897872f3925a633185c90b9e19a42a4804b0092013c4fe83fb091a25a494789b6918b331c20cc1d516e10846bcb859b2dc21b142a4854d0422078c2e485c30c7e1064ba197991aea152402588fd13fa2314a6981d5136e37d46ce846b1be535d6bcb97990b365b842e485c30c7e10ac2a4854d0422078c90e91f311f227ec461899703aa042c6ba5799adc217242e197970c7e10ac2a4854d0422078c2e8865d214a095c15c83012f395b86b708b8b1a0615cc154827725cb1a0c97254e78a92539ab70d6e12f35539e1c294e6adc35e5c36285490a9a08440f185c90ba2170c32e82b92dc20c1c1808309214a096437694c501ba0e14a239326adc315242a6821103c617242e882572f3209b4b70579f846e383abcec6ed288d5e6ea67979b299e15242a6821103c65e746fd8de903aa0724592579d972a533cbb5579b8a925dac68f57858422198c2a4865d264e4b04bc25799af2e1b14a62830f1c595e5e2a497958422169403882baaf271d441185791a7425a84ae8578faa72480297cd2f92f1b05d40b58d6eaf170844ba95789841e3aa2bc3c5c90b860c3431f52b38b92170c95957858b92170c31f57838bc25c02a65d4cb1b2d4cbe69f8dc70452) (ReplayFast.packedGroup 6 0x1232029c0531aa512966a980cf1c9a01446a980cd0186030410084a51abe053c37f44a5840201446a980c3094a36746b544a5862612946be8ae7171a23ac6b48d650ab235725c6cae7007a00ec5c68df1062236025c6c03b007a3872252cd7d070615245738313094a23ac01e803b139e23a470e81210662153c6ed8e17053e366a475c049029e0e0c961909107e25072252c1210a92355c6b48d5d1ac20a7c4758b8d11d2153c96182071ab508060428dd880a3354c028853300a7033c72640519aa6033c331866900a2123427b8d871c9901466a980851a6e34ec029820100a214dc6cc42018a6e374a029c1210662173c2e183d50a7a3762028c519019a030c042805100a604842a485371ab2371c6e78d7d04020c8c235921d069a30bc670879d066a1f542524d3b9a6e354c067808502420cc42e785c307a237446d28e3b1c8a11ac2988e450242391c1d3844f183534de6a980c3019e15242a58da106ba0fdc6b3473186ee534a0ccc147036102160298121019603146aa808529e634dc6be82011aa2350c6ce8d49064615640cc8d3b2b5a34f40798d411a8a0d3439894d49a8b36746a4846508d6353429983832895350604280cb033234ec02994f3018a34dc6aa82011a8635f46a88d9d1a9215646d38121064601240608d391b6611ac6a68383041a53f46a2828b1a8136ceaaf881e9b4f04842a4803d139e153c6a04199810a032c6aa80c51a6e08046a194f31afa35446ce8d490ab20484a7e8d410a9e15240cc8aa8810b4cbc06280851ad536761f68d86810b56b40424d9382420cc46ce85591bb5021604285cf0cd253e42664d878a92152caae4d7d870a369a6b7c32306911d163a281169aab03447074d1f86c649f2206c36724f9048671c95cb1c72152caa9812083d7153470688a503d50dd68e88de6824304840f48d7d0a9a073471b81ea824335f471c8def0242152c1ba840d29e205246dd8d4c881b0dd471c8def0a9636341a083c7271e35321bac3751c72152c20683411c7237bc92781210a420f1c9c78d4a881b04841ba85211afa38e46f7924f0a9653aca7881491b7205ac6a543759c72152c68f8e391bde493c0908db31bde38e4927928f1afa364c1ba840d1b7e048409d82a91be638a46ee8d5300aa1ef40b58d551b0e04346db4d55a49e35540a492051b8135561ec8d891ade104c1ee86251aaa35ec06d95aa9c5338a471c4df39bde38e42a5938f29e2354a206cdbf024204ec1548e39249e152ca64834100e20f1ca798ddd00aa1ef42068d4b02d605d46dc4ddd806a00c49994dbf9c6e37ca6d9c0c124be53cc042954e86eb0dd471c4d939b66364c6a84db39c7238a46f74d7d9c7237bc2a58d7d1b6653c46a84db39c7237bc6be86630cba1b34090924f0a960d041e38d4d1a963514357852109ca23726becd7d1b27048471c817502d6364c6ee8dbe9afb048471c92df02ea05ac6be8ddd1b654b7e96f81210cc619743668e391bde4e3c9f78d8d299201c46ddd20502d636ea9f7ce390d5e23742a584e5068136e66c492051b714b7e0908e391bde493c96f94eb271f05d409052df824238e46f7924f299201c4902816b2a1137be71c8def25bd4cce6a094db1a894b7e71c854b0b864b7c2e79766a65f034c068925f173a381a96fce390cd253242e784cd00da4a42727ce4f02ee3632966c5490b0215ec4e852b18d065af22b4c46b0ad137ce02380451be511862308e3e9c3704e470d525f81a65412910ccad0aee32aa709ce512a163902416cded105a384a8fec0f329c5347e1cc8340824304846ec8e391a3e35aca64818d24d5347e71c91fd0a6235aca1e85c30b9e347a0c3c54d0a960124042802d0cd219ac0c38183020d47f66f78e38a12301249554e319c920f747204e2380f253726d3c5491b4d38061b295a69b4f18e48f64d1f87a63802230ce4f08d6369a207c43b08c1048671c85cf0cd2048468f8e23081d38a62a594f0881f36b402080a50cc617242e7854b0cba34fc01892f902e6030cae58dd51ba6493c1ba94bd212237441fd8dcf0682554c6e486cd07ba0e646eb813d0d5e103a68fc1211c72152c71492892b96493c68f95531c6238b4331865d297a0c4436591e7a9a22aec89fce5d2eda393268fce39014a00fc33186690cd6197468f91a500be532268fd289031614c468f50e78a62559a718c5c90b8618ea714ce390242173c3348e239c020f1c2664e118b92170c2a4859f2f1218fa700c54b068137d614e953e824338e40908def86fa53226b9cd731baa05ec69f4de38a66061407387b9829e06c2090ce391bb204841bac3751c0104860c281210f72347e93594c88f7314c4a64805f2ed2347c07e8daa8243173c2e480a507f6061433186690a960454a6483412b9601b4038835f24d60e6424681210a324fbc7218e4d01920f7420687b90fb23954098846b1cb612942708c74991b037c0d8440f8a92323464285750af2103a6eec0f7299201c40874dc58cc619a4025804f0919370e024938e9b6b08eca6e4da38b86368a6d7c3c12b75368e32e86ea9b4315242a591e69b2f1294b9384a89a3f15342a580392ea10806100824b24bd2e7604292d083af07bc14f81d696c7097c573825a842317242e1977d04225dcc31e42118422170c3fd927516630814ba942118cc6197471b821095a7)) (q (ReplayFast.packedGroup 6 0x252a113c3330db20be403080670732137427684371ab900be17e83330bf217a417c867d05821ab436a803b007200bc01f8e831fa6365411482271f861b747d5884d061a0c4494d880b10223ed47c18bd1064a0e740fa81390196153c1b696310f321e543ee87152de616324a5c03b007a3e42199c33313c20be4491c03b007a5b32199c33305f20b0434382db0dda17c44918b91126d248e19982f905b600ec01e91c886670be4199891312461c346b2890086670ccc479833305f223943868d6690271a042f296be8aa71a142f288128667154c17e82e305824b9c94e885f129627844e9833324c6273a4a5c2fd25ce1e0c96b82f90582356450080570bde252c19a8d489ab30be46b293a10ae64bac38689428aa70bf42a98d069a934b9cb5091b897a317e43144bb18bda5b625c8c03b0072042c04d8e82971b09f46c14a07a6f24b548dc496f8bd64a0a466c2db24dd231e14e8e8490c3026c75944a183a64bda17cc97509420be4430930b132121861609591126200e401e864b8136350a2d9c6a30b221b1a199c59125d50be617e88d3066621dc42d87ab12de234c25085b3129e154c483821d05f25c6c4c891e3176224c22a9c55305f916ce42b91bf11a60bf4973885b25ae128400a8065120e087417c95c903c60b04351806300ce144425c91c3274226442b993ac89430bf442291a911a60cce34c92a30dee49dc48388770c0a26046a4894e8583281c1608673171a0ccc46991c303920abc13b85b286672e3450385e905fa0b043398235005e2e44430864b118e4fb4426884b25ae1d341994447807200fcb25922b11990cce19987ef042e1a3436a82790392419425084472e5e2f42325cb91171a281c160821d23860724426864b25ae232cb4693a111d216042a48617241e23b25c8c2c1171a281c17e86d50d1a150c8e182af04ee593a5c6c2fd140e0b04339868d0daa018c01f8065171a212c3f782bb12ea239415786b505231d9415782771f5e0a4422b8e14971b281c16089618ce6510a48ec5f91127176ca4c42c1940e17a447782fd0d32281c4c4867d05825264449891d0bf2181455d8d4912c1281e5c68a071ab2252c4c88063007200f40328b911246087415d8b991ad618441368ddf241d35ae4798a01289e27825c8c2bd1721358634c90ec971b356401c803f171a24dc2f8838f09d20f525c6cd6b171a00ec01e8f87021635826b5c2db007600f46b596cd120d35ae17e96271acf232c6b2c5f109d200e401f838f07a92e3601d8039007a26244a386810392359416d891d02165acc7388173171935964c4803b007a471a6accd591aca1c346ac8d6500c601944ed88e505760abc01d80390136042c73a4d659312358646982fd2c4e241c4ba82db263e513c33092851301357e19a81c9219d357601d8039007e3a04b0a8fce9ab713b47794d5993222e640328063057600ec0858fb49aaf115c86b4d5583925a6a6a8d1b71a9b47149154d4984da48ca6a2cf2f2371350e0e48eb29a8315ec4e746b38ce60a2c3594d3b8a864b1a69bc1c92bb126ae2ed86e085fb0bf48fb89aa9a57176c3724c2f932e042c4f3803b007a0724386894d2b22272426a8b8d89d23e3a4d5c99700c6018401d803d00ca019cb6689e892530cd404d8ec085fb2e3417e8928922f018c01d803f00ce59a484b84bc86b339dc7bd816b1ed50bf65c68063002e019c48b898909e613044b788770a260bf44b592a50a2a12644be83591a56253a48bc917135613cc46e49ab9c5e245e031801700ce146426089ab0a1230bc2328355122e0a144668d37267e23a269bc49d1a55245e033801708ca0d5424e890305ea4a9448b8d2b868e4642617cc2f2596242a617c2850a0a23624d5c8ef00c60184009801700ca019c17a91f5254a1aa48fc89f106b2048c4d584910a1225841a39103202a0a848b44b9191e60a144914b8d971a4984032861b05f6087400a8b9104be4a940f14b9991e60abc5034b9180c200440ca850901712e3647c8a09132e0abc13b806500c60aec33b810b1722133c5c6803b1f592e4601d810b17223eb25c6c2db171a283a5c8c03b05b6283c08584e11f652e362f4887c925323e44cb8a09050a24a2595c5e9165525a610b906491d7150c406874920c9229696e93a0905b53dc420479f866a46e2387c70f2ba116ae02680490ba6172c12f44a582ba0a04af5420180620104a6f418780d601bcad240998d3a16aa028c051013256ec0608183a4021724ab540998402014406084a50f3e02640c1803902420cc42e193cd030e5c649ca479f8182048419885cf0cd2170c1e6940909990266252854d0132229410083112a0d1bfe1c386c9096d026625280510cd219ac04c8053098e041a252c20100a20304aad943483070c4c04ccde11abe03247034053807215342a58dc280a3354c0668051094a014c3988da1105a380c6cf80cd1c1611ac0618d5f010a371c0608099028e1bfa04cc0cd0186357c0428dc7018204841988d7b12d205bc04c8db10f3e060c1ec9308905b014c25287311b42021409083310a9235f44168ae7062636646e98dd7243a373c2358ce129b63732416c053094a02144168ae70cc635f432e86cd0e623684a7e94d10a922e445cc8b7b1b26384a416cae71a5620b46d5829f1bf520b6573830b10591cc633186690e62) (q (ReplayFast.packedGroup 6 0x189e1488289141e176c01788c30bfa00e401f862711660ff420083cf129922ce1488289141e176c01788c30bfa189c20088a189ca253243bc28900ae28141488a0f0e2719fc36e45b58512015c2848a0505220a24507802f1186575c4f345018bb60b84aea44eb880a0d1c8c7439b805e005400b80670e250cceae881c9234e20ea02bc4eb0522015c2f785c106660a24017806300c20054032806703be4bdc16e94771186283c4f4894d073627ea275c291051213ac5078a0911f24fac8b1899689d713ac0328063057600bc00a81df0522019c30682f1293a564c952865b0cce198c279892910ee140426784ed0bde483c10985a50c7a09842da88c111e62e644f089f703aa3c922dad379109a212c3a6876520ca276c2da88e490ef019c03184bd1312234ca48896a8a03019c03184bd00ca0aec148803b007e3ea45cc84d3122d13ae199829105b90cce275829100ae17bc017801500ca077c97b833311e6228447288cb11d20e6e36982150c060e6a199c065005e00540ef829100ae1704144806300c200e401e80670a0227a419988b328ee07544898eb5214e08a43f34501807a4bc2275c03d051200bc0318013002a01942758a0903be0aec47789db03923fe40918513023d13e60e48ff889d7019403184eb0576019c49884f90a0212f446c82af10ed236601d88d311b2042cb5c487780763eb408588769263019403182bb00ce130489582af11a65c9c8ad44eb8512018c030803d00ca019c47c82bb055e42ec0e489e885230a44031803d00ca13ac49890c505160aec8954931852200ec7e144eb89d649e400986a105221a1c37686ef0b8600541419352925352dc4df4885805e005403281df28dd1f9e10c87e690db248c6a044fd8d064e6a148c4eb24f213f434386a105220b7c17b83010d9215cc436979111090a4627586a10d0e49e41488063002600540328067260e4a9438285a30b921b1c1419097097113f6148806300ce13044948291296e13ac01d84fd1261251e2c096c69263143443b492993b626243868d65128d16fe08584d5093a3f7a275c28909d6282414889c900c600ec0338997098213f624e810b1fc113ae1448c2e85230a4427585ed17bd13ae49482912b220a24030801700ca019c27589971262260435084fd0b7e253c218897d06ae168c20085752e2e46341a3896a89d70a2401784f31186281449482912b222534030806504e6098c27545bf89fa00bc00a801700ce184c2df4291852224a6144806500c6018403384f313d10a46144829109e62822275c039007e24a2148c289052213cc4cb4291851213cc27582910e1a2532275c289007600fc03280670b5228142c08d6509d6042c7e849238b0215dc4f648ab8bda183431e47138c261a9c2dfc4f906aa4cea275c289129a0cd44cb44a183921c4cae8429189d64b82144c5bf05120a4445581c9094122ae030802f00ca09cc01d8039007a274c13190b91f563b24145911522220c3c0ba907a85230a444558289005e018401e806504e642e2148c2910512280413185be91570a441448a010b7e098c455490182de410a455c291007624047d5911505164444455899092030184144802f00ca09ca475c28b1d950a26148803b00720a244758901045226440858e82920323ac148803b007a3e44085899091d70a242df803b007212841148edd1d060b6c0e4828b12263b4c17283011dcd128601e90c505b600f401d8f910b7e55b418290cd05ca042c483428985220a2425089e0915700ec085830d1f551e6613c9402894300f40e484a121720c44ab644a1807a4312144c03b007a00fc2509493250a38ac8628fc3229e19c40e486d513b625d414582890d1a115c22693fa894316fc303821505b61e6448982e52ba209e43c19403244e1a3434a823f13b612844e747998daa16fc303821505b600e401e803f0bca35943cc81c911d63acc1ce90d08f3316fc10a86071202419417286f90e9116fe01788ab005e248c4594291805e16fc455867f052116fe017867d0522228413b84e1021633bc0e488b285230a4436e8845235221343a69267042a098c83288e4888f19f49ae439f821620fa1cdc5e70a8607241cf91b907364de4426874d088e20421cdc39b074e5e4c2df439f8bce1fac3fa879b101a1d444258231073e4de2223c39d04610f7e3058d1485230a441ef802f238621148d4926711550f7e469829185221e641ef86d900ae17bc33e802f11422394b9f88ca87bf00bc45088ef0c0e1a341ef9235238621343a68447119600bc450821500ca00540ef803b0072042c04d903d046e39ca223c3df088e23ba1efc8ef007200fc42b885d0e161c44b4288cb0bde5d041c782a72e4e0f7caee83d08f3323b4148c02f052222ec93388570e165c144e942918d321b543cc894b005e22f433e8063007e019415d91c3055e212c1489376929700bc36c88b300ae17bc16088a68f334a5c9334333a5ee273a192c2771a750bf693b82f98eaa1b6a113d1a9247d00be113802e85830cd426e8a06844f042c17c402f92960ccc17c802f03920b0426e9367109e1ce417e8227033e4f7217ec03b007235fa160c9d306661b6416080570bde24da113c3330db20b74176894b039217a417c84dd05fa00bc11384f5111d0bf617c83330cfa09b418e82a910fa09dc472402f805e) (ReplayFast.packedGroup 6 0x49ec20a838b0c1e152c2a481212aa20cc41fd943d2c950fe623f937086570cacb9388dd09222a5a195ca8114fe126454442458286047c092848b287d024644583f9012100be2f783df25ee1524974949f005e091419594a88b2b165496d45b5802247ca2c9c3e9017a02e421a842f011e1844aac434980222f02004c7250f4202a40048348890b004410181431c6e01342c981df03c6488c351943f02461224242866f0ee20a0c2cb821d2715164e71b81430406009c0de958702461214337433b86460d8419d45018316047a26bc1170f1a0ba223ac047093e124423a44798dd246ba1f0c55b0f660f82231d16b1e9a0f748b7445d806600c473743a980220594a24439d8d221264a3f439b847608e487d42919e7a3ccc11b8f4c845b177c10a8263045903fe65f81c90d06179413c821701fe4e84b5e828d8fd607763fa91a70ea20b0c0b7823081ff03fc65f8cd32386085c13c81c90d061794426884b108a1d343b291a704620a540b782c281ff15cc10b8279197e0724341813f01fe5c34bbc85ed0c1618f4130826f20ca07443a587490eca469c7bb8295058605bc75940ff8ae6085c13c86d7197e07242f2868716e203fc0ee868b0d4a1a8c6548cc70aea33349758b0f25da0b8446286030f061e0495c929b1a7611b42af41dd84f21b5c3418543027e20ec363866f234e10e4976871f161e1a7434f8cc71952185c23c856a81ff2dc413c8cbf0392179433380ff10763b1c58740ff802215cc10b82bd197e07242f2866704ea198414692eb199a5c342ba8cc710761b2436386170ada15ac8d382b906f20774ae882c3242a0a0c16f8a8d02aa06a405880ff03390a3615e828d185232fc341827519a60a446688b71055e2a34b4f84d709ea32d2148c5730d06199c13a86610d920aa4271969e851b32fc1468cd305224a7442891c285232f6410b82750586334c0e486830bca470c426884b0e9a1d94977428d8cc24b3a144c011254e49b2121c4cf16e209fc33382750cc2090c2f885ef09ca0f2c1df8cd3197e073c6668cb50cfe4de40e4969f109e33bc15482af2d361c4466885730d9a123c144840518d2142c54642899d6205d42954243899e09fc1218cd326f2212c3b2884d25ae19fc5b8866704ea198465f969f2742083415485730d923342121cc2909ce17b43748cb5197e073c666809b0392101c75595bb2185083613b82af09f907867e181751db902ee5538a3705c6292a033c035277d0196098811880c7101c2008bbc80c31a1c2b985750d8e015e35189b0807b118c324845c8077004403a820d041e1b2201cc0391f1e113c7c6403988b2355a017c5ef0c16108400bc5930c7500569ea95fb0635004e3a6884d0dc100461448063052200bc01d803d0026005c952805700c2004446088a7116e176c01c88bd0d1e3f9435990da8023015c00a8065005e018c00b92a503c202ec008405780c6005c952805700ca019c2d140bba2f608f4886406180c6005c95280130512015c4368061007227c42ba89da8073005c03185b500ae00e2030c93d0aea24da008c0170022018401785b501763d3c00a8065005e018c00b92a503c2004403085b5017600ec01e8f351e5a3c1411b828b1e7e3d241868f42802f018c17b802f10c6005c2828062807f19fc8f5401780ce16d4031803f05ee0bc416f8013005e005400b83552b6e09dc12189b112fa268c36b882108761a7c3c08d3b139d090e148889903aa1a742fe82770b6a1b4c33f85011206241c485843b2c8500fe03182f710cd004e02b803f002623b201fc057051a274c0318573110a248c55d8289128616d401cc061007200fc03395df0b82172c9c683d50a5e10d2009c02f00ae22ec031828d0ae622144f681d50d3a0a4450089d30bc21b4c00a8011002616d400b895f05be0bc448c821904862082146c057052228044e985e1002a004400985b5002e257c031806500ce0a341cd83570b4627b41ce84ef134d0e7633f803b007216841a387f91dd63f54385817b0dc50a3602b89d30b6a01840338435007e00e4144805712860f3c26782911aaa2802144c5b50512015c4ae828d080e254c2798062851b16d401782891152015c4ae85fd0522258c2f3867f0da601840338399086200e401f8065042a098c1398ec3223638141d3839d24b90a26030806700ae16d41cc8431005e00e401e8065051222ec200827321a90a260308057005e0194139860900ce16d41cc8431007e0ea436d88a1042a0a24704911b1c0a4104426828c8753018c02b840107fe13cc4de428d807a018403380570b6a0e6421890b700763e94146806305220ea41d386e30a1a2262144c06300ae00f411d826304520a2444748a1805e00ec01c8015007a39f47588ec3051608e466446db80c2015c017806504e6019c2da83990862004405d8039007a399c79482291e710a2617b90c880c716d402b8291051200bc03080671186283c50289670bfa19fc2ed8063139210d420286db129a228498146db85220a2450785db005e230c2fe8039007e0f3c26786db1143213443bc80b0efd194e2e983d080c70a241488a0f132e1384031462784c6578a031c28900ae28142da896710ee2134405806311420a2401786531185018e1448057140a16d44b38877109a202c313806300c200f401f806500ce27a48c3854f21b1)))) (q (q (ReplayFast.packedGroup 6 0x1a1c35186c916e20aa413b84fc904b085441247e389d249e44ee8c4b0216277427484e724f20b6c3f18d031a46524c34386ed1a42171c203809b27b639dcadd8fba8fc7277493c87e305b61984a3d8ab08fc7139c0499727099e49e416d928513be348434982af0d0a101c3f149e1a42620f24efd279172927762749279027e0b6c085870d13ba1984333827f2c425ac24eed47b14d5276e26382d693b30b6c8b349d38e1a2a324dcc9c3149a0b6c2f88a6113722a7404d89cf880e27362f88edd2b76455a4e4c09b0216137c74049c38bf221fc51c49b99506221c273891329c2042c7e149af80e24d824d3c2f915c1268e8d48ae0934358a44f9499784f234ea194c38106520cfa4c8c0d92a2d2626098836508d6365a254c1310952260696980648e8b0aa427e40a78d0e475a003c03302660344384400583da509439180a7000a001c3a2497b829655124b9c29d0235256e17293ca92af0874176825a87db0ddc1f69596928b4e845fb494184d616d43bfc68723de1b2c3bf8318925f524c2f6892e926b1a645cd492f8d461644974830d23dd249e3df87610d0a042c431945d08bd248616d924491e3182c2f685d4916317b431f4897870a10da009c5e709c6004c8de474fa9ca4f5473f46db85b608922dec2632bf1155605096af01450eb60188035006e00cc7c78e71078e3e2a118c2f1260d05f636d85bd006a00cc1d6817d046223c413b89df0aaa1a0cb5d42318bca277a0bec74f0bd200c401a803326f219fc426884b109e1d343b2873904620a540be821504ea09dc0aa88b12bd628e21d6c897075923fe33f8cee91471acc3428940912f16f40188035006e00cc45189c31242085c47f89ff0bbe08c43a587c3112e141c4c789af092200f247fc8ff141a17fc43f88f091ff1a847cd889691df176c9ef8ae0914723bc2dc8217042a228c8fb89270d2a12ea477c5e9006200d44c886e08e6f19fc39b45bd85b6521c4778035006e24bc2de85eb0f3615544b948ef806a00dc49a88ff0d0a23bc2de4935806a00cc342827911de0a543b392d7006a00dc2de91b91269250621d9618927700d401b85e11301246e86d90d30ab242c2488ce8b1dea11ac7764905810e059a477c0350066268a466c5a124a24a6245ac0e104e5220e90f951a8db71b6c27a888291130b9c477480d85ce48d236dc3ad132e1b6c27a88968e9f1784b4b89888e6f00d401996c48db700c401a80370db6276439b8945248a0b6c8dc891b0bca1fd410b97928e6f1b6c4ec870d130d1b6eac886870066139c2798bb12db21bbc2eb82db0db623fc49a874f12811b6e01987370db6280c4f2874f8aea09e445e47378bfe1b542a280350db6085c8de874b0e921e6c40683890aaa13c44ab46db92221c3448243ad875a26e427a8888875b0eb426a897a875b1b6c4d083ad12f51b6e2838888875b0eb44ad89c913f200dc0198491007a55dc3df43ad934e27d41d6893b139227e401b80330a06268434b897b092200f43df91a924ee1b6c4f543ad8e9e1cdc1d6474f806a4b5c4bd939913990eb60188035006e00cc0bf817d02aa16f43e188b5237a1d3c3d683ad0a4200f44bd48b5934e27d410b82151362233445a49c98a1a22222aac035006e1a0c2aa49bfa8d246e24ded2ff0461269e4cb89cc93471f0c3b296230cae0a524cbc5e126164b544c44991909a1d341184989806a00dc4c0c67b0aa90ec692483b092ff13a4b51401180224aba4bec01113f9057e008815e92eb0044bc2496b80224f4a4b3c0111925190e008864292c70044b53421b8022086a4afc01112fd257600892c892a7004495f494f802247c24a6c0112949252e00889dc92870044a47493d8022525a49bc011260924c600891a492570044495492980224b02491c0112585246600891a0922f0044955491380224952485c01124ad241e00892529207004490a402d802200b203ac01100e915a6098856891df075447748f99dba08a486248f395a20b9c1728b4291df3d14928969091db07949b582050d9d23a62a1868304ee20a237ec6fd0db923960088383253d2366097811681131734044441186de104244cc5fd11311b9602386e48943085c250403f84f200fa469c0471c01232e339973a918b1a04b1e48c381265cca460c67f2d3d221633d8884917b179495846b389aa1aca452c217114922ee0a09566916f050487348b38cee4e1a417c2e1105d218e342886291530d846b748a7818a5432450c0c32dbd116e340845a9133177ca354833812a20ca447c5ef24c922163698cd490db1b4caed48678daa5802431c2792789208634293c48f671a0cb5947a1806e54b23c6c4e126991dfe0088387041e4b0a3b8c1f91eb91b960698d1e840f081c18b46db8c1e10542f7838f09d246aa359c68527b10596008816525110f5e1eb889f0d66013c024839307f6183c2fa95a909a2016400c888110f621944488ae110b6202c36d887124020f4a36dc4070bba1dfa359c50307ad13462e085c507f50f5e44f8881003e017c43a888707ae21c419e83ff10f2134419a918287af221c43a88810d66226c2f086db11223b3c44683d710f61b9443c43d7871e013c026801f00ba017cad983d70b824f9a36dc38f003e017c2f793e68d9b196c32f848c8d67007c02f838f0be24f9a347c04f009610fc352848c8c93) (ReplayFast.packedGroup 6 0x143452f4539813210b4343853904f257448d3870f1826177c3af8c190d424c6c608475f8132304c2fc887f168d1c3e04c842d0a721c3c04c875f18ae1434532475faba2469c13c86870bbe214c352931b189610142fd91f70a261d7c50b48538bbe57443c087cf234e09e4343885316aa30dc34f891511ce314a48ac347191630a2473c6a310ef4c6c6254853880a17ecae887810f9e47dc3af8aeb15921a7c4298af1254a0bdc50b4853868e322c574475f8bbe574443b87828a73026429c875f04862ecc5db8405148a0bdc8b9475f81321c3e30291d3246a1a645a94539974e0b6c8a482ef14b1026629c870f0132239c13c97912ba215cc3c187810d9e4b5c3b282a91a8914e64a688530a721c3c13781d1292657ec181831111ce59143d889eb219914e649794930bda2ec4473870f10a61d7c8f786a50c8214e48f089148ebf59143d886ad099e05f431082b728160c3c180830d03a21fec320936b2b7614e448a80c101ba279c3af89eb93e227ac845854f210d27c67e5854f1f8927ae4f5854f02ea3b7a4f5c1751dc91d7e02290cb20d23e2485a90c71e4e0db40fd813304721d7a4a6c5730e1e0264473979090a713a45d84835805200ac141475380e601bc25c47498c0a48d4b4892630d322dda387c70f0132239c5d88687259e1d2427387531a0632fcae887830f021eac3e191e30ee71acc644850319cd1d4e5d884e70d0e4b3ca4986a1260e1834282850906020c0c3658b3f11611d26625850d14c11c3e49788e701321d243878cb68e9302644738bb1125e1a1c273874919f64b3cae88c430f061e043d587c323c61acc641850319c11d26473870f01331d243a9949305b62934b768bf9167a09dc49789b1013215cc4738d0d0ee6112c17988348ea727d413b87490ae6154c04c47498bda1fec04c949305b624bc4d888e710a61d4c4f58749297a0c040e489f08e93524c16d892f13621a1c2f687fb01321d24429875313d64b3c5d884e711ce47bc36786a50f62478448a8303129a27c60858f88929b25342a7912c93d72cf40ea8ade929b3f2c1459132922b190431e860f2cad214e5d884e710a60744039806b00de0adc4a684b90d4a47ba3a9c5ed0d0e02643a492cf0ff6239c3569493125e2ec4267817d05b618843a995fb061a0c44181800321ca42a483790fd1d6e43d40fe80cb0272153c1b689150b1d1d4e3a48687259e2ec427385ed0ff6239c3569493125e133c0be86210c8218f43078753085e01ac03480c101ba039c0f2811313ce0c048f795690d9d279e854906f21fa43d47ca8f3103ee153c1b681330082163a3a9c07100e60e0c08981e50d9e0c0487c90f508ae3e523a4c687259e524cb2283430d9e0df41868640847f0b6c5ec4099a9260b6c04c89e717b202642f687fb29260b6c49789b111ce2ec436a85ff166e2f3c56c81d5047e13a45d4423f842a0724af091bd07121d245dc87530c1e4c0411f49e983922fba4f3d49311560c0c98348f784ee2cca3fbc277166d069e13b8b448133026413b949305b62cda04cc57329260b6c49789b111ce1a1c3fb81a701321b2c15488f727024b9459e48f7a5ca2b7a04cc7f7125e069c476949305b626c447386a10d4a02623b9cb3d08962b7a04cd4670ae62f6459b8bcf15b22f2c36a868303921dcc0ea809908d242ba0d3d49305b65cd42f6927504da18442cd949305b624bc47396e3009250f406e85b5063a277c0d391db17511fde3fb823529260b6c52482f313e51fdea4982db0d7215cc49789b10d0e2cdc5e78ad9089617940e487f71075239e16f892f13d627c417282e311ce2b2c46b89e91465069e2cd861104da49d4b7196cb084e01244b585b511ee0c740d3859291cf24bc16f89eb13e20b9417189f711ce15cc40948e78b3628e456788e713ca184413689e693ef17b434387fb259e2b243868ace93e3524c16d868713e22cdc9678b330e1a2cf24fad49305b62cdc5d88b3d0e1a13a459949f193d60b7c17389f113e7524c16d892f15b224244f48a4893e309dc4f582e705be20d6085949305b62ec42f6892f0d0e139c96788350ff62b543868ade906b15cc2cd88bd149a2b7c308826d24ea5b8c898883493db15cc45e49eb85be4c1ca4982db176227ac5ec8bf90e1a13a45db49eb85be4c1c5d889eb16e22e5438684e916a927ae16f93070bda24bc13e82e113d615cc2cd89ed0c2209b493a96e3009203744b585b5063a069c5588553151927b65878553164927ae17082df260e17b434387fb161e4b3c57b870d164927a630892eb04da166c4f289e7a26216d418e49e5834e06a44b549df835e06b44ef896b096614fc32149df835e06b44a6896b0852529a3abc5270eae1b82146cd030ae6090c5f9821704f217940e493a1051a22f24eec57527410576140815d05a519de33b947093a70abc34986b4928f251c0ef477f8efe0c5a403c6a325ae489c9d0937b100e251e10182050d91201e0e981df100e0b7ca5a47e38dde1bc433093c68e970b6c921424385b6090cb51927922ce1bbc8ea86f10cc21a1c17685c72d6a4f6c3a587e313922bda3f1c9c91896315c4a38c5a8e9730a43a58b0e848749e416d84e90fc630a465f8243161e1d2c942866128f6274a121d27905b60874176931f048647723a5cccd197e4d6cb63874b0ae615d4b868765198e)) (q (ReplayFast.packedGroup 6 0x4f6c0bf914905de26e20bfccb902163edc1778aaa81ff1a1c3778015099e48bc04c80ff17ee311465c82172ba2026c08587830f021e143a687650e7240f443192bd02fd03fe34386ef09ce005491786ed01fe11d4053447982721dc207fc0ff0d0e1bbc2738015245e029c203840117d231e428589c281ff1a1c37784e7002a48bc053853901fe101c68191f7163103fe34386ef09ce005437685c3099e48bc04c80a70a7211e48fb8bf901fe340cae887830f021eac3e183af0ee514e600a86870dde139c91780a70dda170c1318539179e2fe404d810b0d425884b074539802a1a1c37784e7245e029c268c2790fa511e65838b2502161a842849621085a3eea23ac09b1399105ea1b82d7039e199c14084170f62518220dd621297a044c3518bf4882f07247c39033296605a49ea906687570744a3382b70d9d0d7e121883a86970adc0e841b98372073a199c279066509a61d58335137d081e20d841700e906469c88bcc816b2e3c5b6870d16a502ae27e92e32371005634386ef09ce0644497820705be1a1c91780150132431476e915f006a07dc05a942b085a27d41c1837706fa0d7c1ec82350d9e456c8a9914f0626011c84280cb0276505c02a87230f4602ac1a58f4b049643ca05ac19122be0b7c343922f002a3b7410390c5016a24bc37685c12bbe02648ab8475229e591436382690d464ed443b85750c46340c43f8b8088eb0e8c2a783db98960b8c5a742698d0e1bb437786cf062611e20c8c0b5057a24bc34386ed0b820b7caef922f0132083c0c8942b0b461a8cb14894112521dfca0991af0e1d06462b980b5057a24bc130820705be1a1c91780150dda1704aef809906be27cc1c3838506f60e0411a875f03221a9435d912b218a455c76e914f22a6456c0fa80cf0746011c191813d0e3214e499b872308ea124445083db101d06462b98387070a0e04497805f05be1dfc18980b5057a24bc13082df0d0e48bc00a91af22ae3b748a783a30a7102d649782df0d0e1bb42e385c513d6064405a94b505a2199c3368281128213441bd8381065e09a2268d4b50d8e2564134d4b1005902d649782df13d609ac34386ed0322081c917801501321ae42da80b5112e0df48628edd0d0e48bc8a7915f0a9e026c5d740b5a2ae24bc16f89eb04d61a1c37681910d7216d418982b904d20984103922f002a1704aef86ef0132018c49180b50d7a59144b3856b09a2131c4d8824b1f0a246c48a854f17d22ebc2038bf6922b428c77c816b20c502d604c86870dda170416f95df125e098435c89eb04d606442da892306260aa4103922f002a175c37786c713e21a2c35189b10bfe251405a8345122a15d4af8855a922b34dc5d940b58bfe24bc13086870dda175c04c84d1016a1bdc42d89150aea29424a2c47917d1248e15486870dda175c2b994130b2e27c44d885ff0d2a1bdc42d8915a5ae202c31489448d7324bc16f89eb04d609a434386ed032248bc04c83190efe1a8c35c86cf23da225c93591570a16018a35cc6ad0d721ec4491838324d6142c48a806320363f748cd913d01de37d24f5c0990d0e48bc37685c105be577c00a820713d6090c4fc89fb05ce2e045c78b4f080e20924fdcaef01363b724fcc20725e127ae4f592f113ef550456f49f380da27ca4fad4ad285627ce039827293e330145fc81a700c3018497249eb976e34dc5fc406380c64e9c5f6406380c62eb42028ba693cf28e4519870d145d276e821905b129b1894831492fa22a0b7c343922f002a081c47c4915831649aa103c2df03a20adc103480f8dae24541718ce7101e30da48ac6d716962dd4407c217101d21de5c182e31a1520ee07f8bd8900f090c60241918b8e17040c8475f806e00d40188eae8e1f1c3c5f98b8b05c22c82387c70f15ba0b9c59d470f85ca0b8c56645398d0e48bc5d688a518710a8e1718a2a83bb085c0e4883b2742077445e40578bbe072441d89dd00ad09fe0e581d104d2095a053c27f10ae46fcae8827f10b6029c13a827716664b5c04c868705b64c7c3768b53159217045a7880713ba2d42053c2a3014e26c416d914905de298a053c27f014e216c91392d713ba14e416d8b4f2c4a45241768aee8a7309fc42d92d7014e27745d740a781322ecc29c8667014e299229cc53918890a8e13f88590ede216c96b80990d0e1a8c3878bb3188a090c16d93a10dda2d4c2b985c123de15b415481d305451c3e2ef86a304fe216c343870f175e090c16d85f90dda45242e082ed15de098c10a96088e1f1a8c13f8539a3521a1c2f242a38d320a8a13fc27f0a721d7c13c870e8ebf090c2848bb68e1f09fc29c80990e1e315c28a8a648e1f1c3c13f85390a12177cae887810f8621dc61b86a50ebd239e2ba979090ef1acc614475faba2469c34388768e1f09fc1218099187a2eb462085df04f257448fb91a715da214c1318c3b0fce2d3213fc539013209fc13c95d1234e1c3c61e85df0ebe214e34386a3263630e22f2c5e526351c3eae891a701321a1c3878ae1246e193c345885309aa249a429c50318351c3eae887810eca308c13c97570392311213fc53901321a1c38782db0dde1bb42e393db10a63114611810b13b63e1c13f81ce90a70b6c91b91490d320bbc517470f97662b842818baa8a7314e4607870f2d2230ac2838a5e8ebf498c61d470f9882) (q (ReplayFast.packedGroup 6 0x28405584b906f215ac14188468157005434386eb05b6170c01c86bd0b8a19bc1a180ab09ea1142141c0150d0e1bac2f882db0b8600e435e866f06860284141434380461dfa141c6870dd6170c01c86bd0cde005418085c12bbe17c42e3830d056e0aa416d809900c2095c14189cd11ae26fc57b4283813606f426f8ef6837b005418086870dd61704aef85f1297a0c3c18682b705520b6c04c890906bd01860de81e28073005418086870dd617c42e294bd061e00e442395e9099900e604c80ff056e0ae400a8301061a0c3c34386eb0072170c35d866f05b620d403085f10b82577c2e3828306865dbc05189b904ae06f412943438132005416d80ff056e0ae4180830d061e1a1c37585c12bbe00e435d85c30cde20d403085f10b8a165cb1485b506864ce41aa84cd2a320facaf480ea8687159c05980b10a2d0a0e34386eb0b8619bc2e385c50b821c3c12b81bd050602ae08284cc80c31aec2e08541070a4c9cb148349040e03741aa8567267100e600a83010d0e1bac2e095df0be20aa416d80990d8e1a8c1a1803900c202ac4e689bf04f2314c62b86f9189527364d88bb311ee1be45d749bf85520b8c5a88b53169e15d413c92e4928b005416d835f17520b8c5a440ab80c21a1c36386a3002a0c0437585c12bbe17c4a5e830f061a0adc15482db013202ac1af809b12131dc43c29323279a45d477b477193621fdc5e78bd30df315d497240ab89be59a2030c687002a0c0437585f1297a0c3c18682db0132018405588470a574f34add85670a8212145e640ab89be4592030c6870dd617c400a94bd061e0c0405385412b76211a01cc6870d8e1a8c1a18015060200e403084d522f1018628c801506021a1c37585c12bbe0adc0e885f105520b6c04c835f014e02ac3fb8bcf00c22f4a055c6f90a561bba01cc01506021a1c37585c12bbe17c416d8099007202ac1af8ba916921e1c61140ab89aa1a1c36386a3068652f4b344039856e1a1c36386a30dd6170400a830d060200e42f89323279a1364b954039802a1a1c37585f1297a0c3c01c89b909b257a4add90a10ee2467201cc01506021a1c37585c12bbe0adc0e885f1297a0b6c48480ab039200e44a249b9802a0c0434386eb0b82577c2f8830f05720b6c98684d509b225161af878517510d0e00a83010d0e1bac2e095df0be2171ca5e830f061a0ae415b82db06620d0c1a0806d06fa00ac051854103c6095c4a289b90156136498640ab802a0c0434386eb0b82577c2f882a905b62424055827911ed26e600a830f297a0c0442349458e1e211a4a0ca4b2f222a72497d1712192153c8b04929804e043a491c6990d2a1a5c5bb491b8a42416a376c2790dd924265d78c4b05ca2bba46bc2e105ca2d52412c29f097d208e7c18f7502d63a0a3b8c5210a27416c1a5c1691fb908fe83f91410a4244f207fc4ef01fe248c289891b06961a9400a80990d0e08fc18794bd0d720d7c39cc73916ce1284655473987321be420386ef01361ce40e4877102d241aa295c5f925b214aa37ccb6d1972128617184a0847f248c289834b002a0b6c41d86a523de15cc07f892312360d2c04c823f05be0bccb8e84850a565e4465c452ba8b2206410b86f8890b32bc2688b04847f1a948f7857301fe0d2c343823f2b8a32ac0eec27903b908fe35286870d9612c48f7933101fe248c48d83990696026411f89850136121449b831d27aa06a403a820b1a8632e2242cb0b05ca128465c423f8d4a1a1c36584b1091e47bc2b9933101fe246c1a5840728b220648d48d0711ae08fc4128aca847f15cca2c88230e22101c49b831d033e136429540ff9246246c1a586a5002a0b6c04c8687047e2f4c48484ef179a1364203882515b20bcc07f91ef26621b2c2b9848f0962516449b8823063a1c440cf852a81ff248c1a5801505b602645e9891b09de2f34203882515b20bcc04d890907321a9434382a9061a0c3c3fb89290ae61b1c25785b50162121423d95e9269e03fc7784929a5ca2f3a11fc9230a260d2c11f801492470d2c00a82db149202641a58a870a0a2a343c38a3292370d2c00a82db0132521c48d85131752308c61487871691246ea43834b14b5036e06c80db063921de30a83fa901f0b9450d478585ca34120dfc1bf044a1dfe01082828e7309e410b82c3234e1794377c78716d10d2e35286b90e721bbca43868702160d2c04d84070efe1b2c3d887708eff026ca5e87708d730744a3382b723dd0d2e34386a5290e141435c834b2d9a312a1a5c6870d4a521c39c834b0d721e1cb668b4e8e73521c04c834b04f21a1c3528739188a29942f2850d234e315c97380b48e730264386850715550d2e35286870d721bbca43801505b602641a5809b0efd0d2e08594870d4a005416d8baf11ee22f42b991ef06961ce23bfc10b0e1a2fdc3b9c4070ee33a0cadd8fdc8e735b345d746ef89de141ca438a9d0e1a297a376c27716751ae63d88623a97a1b2a29cc10b0d0a1a1c8f786c70552123cb0f448584aa12140ce4417a6da5d5a07fc42d086e50ac30e9130802b1a1c37784e7002a48bc07f8417014e14e425081908a73026400a80ff082e1a1c37784e7245e029c34386ed0942026c38689cf17a511d68a7964922ad105e07f86870dde1bb42e3922f098e105a0bfc6a323dd03fe07f824301321a1c00a86ed0b8e) (ReplayFast.packedGroup 6 0x7240ee89dd11ce1fd44a28751237907765b584a1184106f62ec868723de15cc0ee41a7802a0b6c5e7801505b620ec37780b482fb15ac40a40b182161a1413c86d708761a5c0588926816b05f404c8687259e02d20bec03901fe005416d809904ee05f44038bd317c21b5434c810b0d0a10ec0d389b10a8a1c7c3b0975703922fda0d3c6a323de27b45fb417d813209dc07f817d034e12543c087652eae072467141a7813200e413b817d034e5d640de8d290d4647bc4f68d20837b1a7c21d86850dae151438f87bf0d662afc27a8d10834f1a7c04c827702fa10ec34282e30886215c0d392630876085c6b085431a31069e34f868508760b8c2d786a305c610ec34392e70666469c49384df259e31120bec687199a4b9c94e91a710be05f466086a30bca32e20bec2e324c500e607f801501320aa41808039034e05f40de83db081e069c04c801501fe0aa401c817d060206f41ed8ccd25ce0b8c94e885f09ce089ca95440f90c61d843b491a70f8e1254273840e892b4b9c679440fa34e1acc9738d1087b72db45bc88630ed21f1c35984e7170906f68fb92a5037a09962868a3c837b33a40de8cc1164e218ca6c92ec837b09f436b8545105e2c2c589886308761a149b6417d837a069c01c84cf002a52f4187830d06020aa407f86ad07b647dc952817d254a1b5c267868510c609e408587610ed2469c3e384d125da14e421d869f0d66103c22f871f06d612542a28d791ae222e413245398a1a2872268c4d10a1a28d2268c6b309ce5bc21edc1a7037a00e426794bd055203fc1ed88630ece1da43b587ab0f8e13445bf86b309ce2e2a268c2790dae1a1c2688a350a164b3c5ac83af16951346085868508761a5c6ca865887b7069c0de8039055203fc1ed84d10d4609f4267868710c61da43e386ed08761acc29c84e705191bb6673870d259e30da268c3db034e09f40de86d700720aa407f88630ece1da43b592d70f8e139c2688ced0a57277467344d18d0a10ec34f86b319fa19621edc787034d0d262a184d0837b1a1c967803909ce069c0de8015099e0b6c13c8349014e57443e987830f560ebc41d91f70a122be21a4c015034e06f41a482db05c220ec8fb850d14350d265b8850d146506f60d380150072133c07f86ad0dea0d240be83db05c62d9446a8ae1051e06f21edc0ff0692248c0d395d1253a217c91b434981fe1bd40d386ad044e06f417188d116ca23541478ae0844f0adc00a803903a21a8c0d394bd061e026434384e7259e1ce405341a7802a0c0407f82db0132069c5e9822717b20d243518bcf0bbe2f2c3fb868713464c6a1a4c2a90ee1089e15492a50ee1069e01c84cf002a52f41868301055203fc16d8099034e47dc35095df254a4dac2fa86190d0a26c4085822716822f8413b8ae319d22f0c0ea843b07b5089e08589b1044e2ce456d81d504c63e4a113c10b1362089c131834887b70d1c6bb952e869326c47d08f93047a075477e8b352a3a0d1c7d1422788762b1c56b8277104214e43b385732c39069e295801505b602640d3822717ed069e01c82a901fe005416d8be7034e20843b487c70d66139c5f94227855203fc00a82db06922ce413b8821044e1d821a4c10b07b60e6401c8015297a0aa416d83490136139c3b986ec87b7005416d80ff05520f6c5f381a7176e2084ac8876917e615ae3e386b287b703fc00a82db0d0e0f6c9678baa87b70054a5e82a905b61a1c1a492cf11ed0d2634b843b0daa042c34288210ec202c66ca871e80730d2400a83010d0e1bac2e095df056e07442f894bd05b602c401c89450ad610e41ed456b975e10e608581c91f1d00e605883490d0e1bac2f880392752199421c801506021704aef82b703a2175ca5e830d01fe0b6c2b587850efe1be40de477fa6261dfc4fb47859076357c5fc456b81621a1c37585f100724ea43328439002a0c042e095df297a03fc16d856b10764c4c34282790dae339c5ca810b124e1a7c6c7871e8ad702c41a486870dd617c401c93a90cca10e400a83010b82577c2eb94bd061a0b8c172856b26262b3c3bfc9c9279a159a2b5c2e30dae03fc34381bd16ca150c34b868304f2134638f931a81630d2400a83010d0e1bac2e095df0be20b6c05881bd09be135462584d1175d06f600a82db06be4adc5e740b1869200e43328439002a0c0434386eb0b82577c15b81d10bae171ca5e830f061a0ae407f82db013215ac26f835f013606f437c878505c61ce42b3825714664d0405889028df31b542a187f717964c6c34186970e3d15ae34386eb0be2005418085c12bbe0d244a2852ba97a0adc0e896cc89a30b8c5a6845189ea28ba1a4c2b7002a0744a5e86870dd617c401c93a927e2199418085c12bbe0c3c18680ff05b602643568847279a57a405095bb1d2e159c011894701560d0c22884df09b20d7c295971d0d8a15b44978923069248d44c1828f17a5114604c801505b61a1c37585f101fe0c04186830f297a0adc0e885c1007210e433293a9108e3a5c9e685672bd202ac1a180a10046251cadd82a9014e1504362856d125e273436b834918461a145a98af3189a33a49384349929a05b4904434385062bbc1318c448507137c5e78b0709a232e2055d0891f9205a482a4039802a0c0434386eb0b8217c42e194bd061e0ae407f82db00721af4362866f0686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc01a80311ce1160e3f58aad0af62aa22bec5830b1215f468d47f78fee44bc807829f21ed1fde3fb900505363ff23fbc29d054243a228ad4ff0a2a53b23f5c5812e151f4e2e3973c8f6707e40f6906c8083010c020477581a21dd23d4c61b26451d863b087748eff04cc3bf476181aa1d820dcc1b9039e15343374041808a010478547738ee6237209ac135026604ac7f741d78366075a3b8c7711e3a030c74d479b8f361ecc3d447cb880e101452c47b3819e032472f47a99d46030c78f479b8196034c0628e668687103c1a147859fd6406c7879533202d1dfe09c812d1ec1035e02480d700e91dd683a93f31e711dce2bd96888ee3032c0628e628ed3248c91a4767a61619ec9fc4137826604da3b0c0c71e3d0ef61de95ce8ea301047864739818e033472f4569808615a209bc13702563fca383c12d02763d8a206c04708191be611b823b1df51bbe2f796b68ddb1fec13685668d7300dc99b4687829e551232cc0232a91184e2e185cf07a1179687781ed222116be4b38387269d15ae29783bf135d14e69be802c89a328bc1738a1689430a9c65744959576101c2028c1488e71aac246445184f22294b6192e486b3409c1ac4005847200121d1c45107463bdc1d08ee887470e8c1d2918688a3461477883a72331110e0c7870488673d041ee911e883739b41ee8eec881f3c1c1ee8fd687b707d40fc90b886bf23e488a43439f6a3c1c7ba8f651f3a04bc412433392023b22175c81d2ca50a36300945a8513048c0ce427ba14205c47c1422791d2215a0eec685276d06fe3358288834f469c8d4827d05c62e1a0bfc5e90c890046024801081ff03cc1b791fd2e4e12a205ac5cf0b920fea058c14f0971029e369944c81333534a3e4057947a0abc55d40398d0e026400a82db01fe015c8fb86a100721b2c8f79331016a0b7c05887b1259e13cc8f084b90146267430981a71392029a058c0b100ae00e4350933123de1a1c36591f701fe005416d809902fe069a058c05709e61a1c05a82df00ae1a8437585f105ee02c401c86cb23de47dc07f809923c2029c0518897090a1364543840701363bba0d3c6a10d0e1ba429684b9135a130c262866f032306fc2ea417f8072015c35080b505ee02c48f7857323ee184c50d8a3325da1e0c94d844b150902d601c80570d424cc434386cb23ee03fc04c95df0b825b6429691e1097201bc0a796fe816300e402b86a123de15cc8fb801505b602640588bd315b25b1c5e740b18072015c35080150d0e1b2c3d880ff05b6026408592cf09e61434284819123c24f84216806309aa028c7ed8f7f1cfa05ac2638f6e80af005416d80570162521c05a8bb70e1a2fe205ad48700ae05fc21d80b10d0a02d401c801505b61b5434b81a709be2ebc0ee854305d5069e04c801505b600e405a8057016205fc21d9487044e09ec3d4868709ce1bac2e181a70d2e1b5408586851b1e0a340ee82eb8fd623dc38f428d8216139cb0883410d0e1bac2e181a71f9e0ebc19a84f1177d09ee34384e70dd6170c0d3810b0d0a1e6c3e181dd09be117c4e4848f27aa56ec2a041dd83ba2eba113c0b500ae1a14085817f0506521c058801505b606420bfc687259e005416d80b101fe015c5d5870d17b902c602b810b016a03fc3438279044e4d1c2ef82170162137c0bf8c2d03921eccbab8173137905fe13d80b502fe015c21d86870132005405884cf0dd6170c0d38217044e4d1c085868505b60b8c6b085431b0a270c18182f3068635e213dc0570d0e02c426f8227268e1142058c687016a015c113934702fe085c342803904f610ec05886a305d60a342a183331ac22d42175c05702fe02d4175822681631b2c3d880b084f702d402b822702fe09ec175c70d051b13d44e1427b8d0e03fc02b8227268e042c04c84e70dd6170c2e281a7185a1ecc21c8155255a1ae20bfc687044e4d1c02b80b50072026413d817f027e1a1c9a3810b034e312c26f84e71fc505fe21d827902161a1438688bd066615cc0bf8c5284f71a1c113934700ae03fc673870d186d089e02b80ff0d0e089c376822700ae02d401c827b051a0bac685428d8d460a348f742eb88761a141998d0284f7085c02b843b044e04fc13c86d702161a1401c80ff0d0e135424893d70f8a1efc3e487ab234e1f2c3b595d10586218cbab827b02b2055c01a81c705d61c7c23985450a8e1c1c3ba835f0d462ae428592cf1922478c629435f8d0e1ab436593312c4212e40948145056a0a746b642eb85be00e407f80990d0e1ab4345869f0d964cc48f084b900de04a40a782b5063a1dd41398789046a0baa113c05702161a1405a835f044e0a0e26a8ae127264f5a113c217016a0d7c2ef869700ae10ec13c810b0d0a005416d80990d0e0f6c2a486a3034e089c5c08a9d25ce0b8c6b091a71b0a249c1798283259e214a1edc0b500ae0d7c1ed85f910fe2e0a1edc21708761a142a283331ac22e021afc27900ae042c05a803901fe0d7c0e488bd2eae15cc2ba876123de469c35192e716ed0d7e05a80ff0f0e2dd21a4c26106390cce2a182790dae1a6cafe89dc844f09e436b8348837b12442198ae0834f1ec420d4057834e0d7c05a81bd002a0b6c07f8bcb0d0e1fdc02b8ae083bb4e844ee857302fe26c202bc85b23524b5c02b41bd8d0e4b3c01c80b5034e0d7c0de86a3042e) (ReplayFast.packedGroup 6 0x40e0818ad0920317244804707828e3232099c1330e0d23c62a488f0975b1a04af343e18c020f8243ec67f10f92e8e640840118812e6628184af0c42509c5b18b94959f57b41639663159d2e563d88ac68eeb1dd48b94b9382da05ac6a74b918cde04145684b8f89625b7223bc477239d2e1e9ba929096ef17c42ea4b698dc219f4b494b6387062d56073843496a711fc0ce48c391ba230cb834b51a95e2b1a5a7d11920020a748884b4d81ba5d6a5a3c72d0e4a098c4504b45a0f63c8c063800494074624501911c968708e475b4b419fc6450c597c28b21b1138e2718a6909be2a2a1c6c37f071a591210dd6a504352c4e1b8858c91e723cc5898c0705c22e8a589c8f3165d15ee2bd8b12874b3b341d283a7226d2cfe2e085c704ad2cf62ed965e96774d5c16c4b37ab461dfa1e1c3c32a850a8e50a82a31425252e4a58dd691ab4fd4a9e8e8c917b22f446a8f7e917b22f40ba81771ddd209616e82211049237e01988de966748e43154b279e0639ac0b78f16964b4d5c16a4b21ae06428477b816b20c12c6675383a7211d2c4e6278c46960b05ac4ed4af79f8605dc8424add819203547a0412f95ba04ba579c9fb13ee05ec4fa4af194f629e46618a7483c307848424947928e26fa577ce8b02ea3d92576c1f503de42c2571d1e104e52b7e0ea8b928ee300e416e47398e721dc2493c2dd063d138e27184e114b523a6099812d1ec9211e474816b02d239d2204c4091ede249c81544098812249c0b58e7c8813211c7bf4015881252bc00a4adda036441c14f913c95b7065c18d4ad993ea26fc56bc17713ed2b560ba8fe4881313cc20484b6928f27ec0ba89f6881313cc4a38408959f378c18e4409802a10248f09290881300542638409070e02c4563d1752ca9297e0ba8ec8800b41ec7918a0f1fea00148394409802a131c2868a5f05e247842048ad70029297e8f0923d0812297c35080150e0a131c567904506fe16d44a6d5a30639102628686a1002a131c2048ac7079e0bc456a4409802a131c52f840909920c0c3bf44c9937e27ec0bc89f488131a843a991f70a12102400a953703ca143401c8a5f0e0a172426486c31299132626481050cde4c7426584c72bda1dfa56bc08708de2b56b028f6695a3021c1658166959f4784a044acba1362b2677881751fb92b1e38284c72841297e00a818527c125362c4894c941f41fc7fa829f20e51ea695287a8940718948c2427b940609ec7f1816d1ee90e361e785f107a60e3419f401589e60052506c1bb03bd005600a89478c424784284975a802b12dc8fb87530a1a4dc401c91e1247a4f8400a954d02a216d4089934503ca0d2c183830d0a12251c8428a091f9a3d941508f9c941305a48284015896e47dc8f087530c4209cc28693e1063a1c0c28484b70d421d4c4f687b10a1a4f848fb8a0923c200541a583872402009401195292a764cec90b4a098a1a4f844e7c7b110450d2e4df89db069605a44e749318cba19ac3348930940f396c6ec816d1b811ce60688738937b09ec4de915c940709ec0b4817720c109ee13d902e9047208c50192f2940b05bc76e4a03904605a40ba8e9894034084800862520351dd6312917a8ec31dd43b0412fa242441c89e901b025e3d5a4ffd0b11f3a0a2c877412f818e04bc00249fd85420a7c89a49f1a0223ffc14d900691f30bd4139401589e623e425b89f1002a13b24f8c7b10a12143431091e113e227f42c488f682470c640ce8151024527f629a850d27c1235e46b908493f3235c841403b81c200ea47cc8f913f127ee7648ef90c4a3bc24fbc9f71f5527e627984b693ef3f943128fdc91f31ec447c49f5a3324494312919e91f313cc28488f893e30e0c21b49ed8c421524baf913e91f323e44e6c03909d923e628689ed0b12188421688f791ee23e44e648f7a13223dc7bf49ed8d4202c41c38305061e1b24382865f13d7172c266439ba2ea0e6a4e7cfab0c4a3f924e6d0591fb605a484c49c9a9d2362247cc17702da3dba289c5132135209e4e1907a8737209c850434b93b60d2c4df429187360a4447c911693873eac0b49042937f482483d49bd82ee05b47b549b9a6ae50e24d1c12f1171194e2e38652878b572c1e2499dab9624224c1c3cf004a0cfa4a6c7f7128d025e1c88096928f28dc5208a31146a34ac51948d791ae3b640b5904c928b413c7e0816f1db524be1318a12924f05a40ba8e929213170c2e783cc8a73170c2e783d482bb52d40ae85389207088c01649018ba22d8a47cc23d21bd23de0b8902a8b131f2c2c4840114e122e614f80048ea3010c3a844bd80da01a425e4409a68a22e4b234403880610245384827904e3dcc0b58e8091d33a3c0ba8f6891cf4be469f978d1a7205a469e48d782f205b474848d59d4605ec84c439b87360a42468d4c7016922f673e81791fb522e6a3783550056077a452d5c118f257042008c3888df11bc04f48979f7605a4824477f8efe44e40bb81791ced1dfe74f8fb11ef515ee2c0857b188504d63bf813490a70514a20435b86f20d6a423c16f1d4503ae0759538836f06dc0e748358bb219d4a3a947e905f42cc887828b1f3d023e011808f28652096140802c902b400c89482a121c5125624a88dc900f176ca4187128fd700cc01b80311cf51d460238750826b04d47af812f1ef116263e58a5e806b)) (q (ReplayFast.packedGroup 6 0x18846b1811915ae240206bc50301b611f406b800b0c4200e48fa811881af036c3d8815101ae002c1888039025a568c23b95fa825b123c1c688bd0c42125409693e91149054606d87b100160c4406b84e90a0e57ec0a841f19ece41120a8c589159504b60968ba3080a306206dc50301b504664f990bd0981036e00580db2bf60c442768b9481b7002c181830d0232036c0f88387095e56ac283888b08ee093c1259411099e05420f8c00b01ae046402485072516222ca03824f049624dc2588983099e11f423d857102a3123c0f88af08233141406b8119095e0dfc005830306220544ad184c7079d05465a987b1065e144a08cc50500160c4408c95a3098e2d4208cc00b08fe0c44181847d0a0e11ec18680d704c211945a387b1099e144c201811901c24b4400c832f096200ec0a882dc823304d43a8879b06664bd453d8a7d10e629b442381190cfa17e4689870886674cf4564840f02ea106a197cbaf080a29ec53e8b3d14f10b2e2ed923b135505463308b3a81af188400583830a061e5a029c5f90bee2ae2005c00b0c42014c89f8383099250a42a681cf2eed014e310800b0cba15242cf94b90cc619ac01c805307520b72029c6210992002c2a4859f007213b4310800b2b960e1c4d69771297201d402995a501ae184a029c4c90016572c31094b90a925064bb88387135a01d428387b908fe19a433584cf020e0b2c309805311a20542165c3872972198ca148ad71261082e14590b8825b101c5d1408d9f2e08dc11d8f3680171324263800b011a188409685072ede1ee2096c00b011a053cade8039025908167e68ee702de415a0ebc3331f5504b6264808d0016053cade86bf0f6213b4096847f0a0e48945a68305091e140c916843f071e1c6c23d87b9012e0cc406085050d8a15cc26781d705920f1430b856317320d0c131833283af177c3c386e10ece21145588a4d034e28e204bc0590ca60cbc04b8824811b023426384c882a312043b0813508ca07a41058205075a04bc5a284030e1211ec08c408d83ae0234a9a80a3011a075c26495350c42002c1c395bd00de169c1e5942929f60514a1e876102a204a423d95430a26158c165434d91ba024c60e41d780160e1c04694fb1045046647487210e521e1408c881f01e63dd2075c32306c20d32046c507011a2734264408d8992131c310808d00160e1c2649429139d035e281941c811b002c35f84b10d4a0e1c075808d00161afc25896dd007203ac00583870962273c06b876109921afc3d886c5026a18842d1871b08f6144c0eb82cb800a04144e141d78ac60b741649438820b0b2c1a140eb80161afc5c7800b0d4a1afc07581d7010e04120ebc4c901d60f2c00587b10d8a04d4267820b075a08142cc81e900d650f43b0812f08f6075c1a142cb82d23fac8238f19117240ea0ebc12f09021d8400286210a061414aa184030c3e05a438482351fd6411c81d90350e82075a046c105010e0232075c4c90f62087a046c105011a03aa082c10502ce0b2ca24421f898e208a005c621043e002c5c8421f8a0e132410f8b4d0f62131c1a5433982de276a10fc507099227ec00595350f72131c58241f1891e54d45d790dd017a02e42028523043e1f942ea880b0bae160cb29400b8c4212c400581f116c6144491241f1801607c44fd85071699002640f80090e5907c626487b113ee05bc26389da825b12c406c80678a0e06c2005c47f0015011e023871500aa1e543d180668003120438c80010e121c8c3ce80a911523d4a033c32328360d32006cfd702ea3bb2005c4c90f6212bc3108465001626fc7fa9429139a0eec22e80431d4e3e0c851907b211e04ac40f81fb019a4c42005c067099218844e684af28521ec40f8800b14be3eaa005c4af0f621194310942900162b5477c400b81a204b4021862128520eec3f5839903f610347418fd306da1c5c38a87090e8e1e54394811900160034114833904c63e442ba81cb03b23e72206c12d0086207c0ba872d2ae63ba20f8c7b115dd019e3d889f700662804096804308ca207c3968729081a448489380d306e21c2403381f12172072c870440d9402119426487b113ee207c3968033025a03444a38a01008610348cd89cd078e4624ab881f903e64514a5090da881b07ec312840d24fa463c1b68a03078e551a582cb05137d1e1e5208ac50f0e29525ccca19145219fcb778a1e899318842648b99227e5dc409083311212368c72d9289281252bcaba8ac6973313242838b990a9218842c196c895b311ec72144c995b213245d983872ac12efe778817b1fb92ece5d98ad9177e54d49484bbf89922b64ade814b04f52ef62c4812e9767132456c95bd02962b1a5a6c0df0f712016402831c95af0fc45a644c995b2141ca9a87b91766132456c89bf13ea2ef40a58ad6977b26fc4fa95352b4a2b5a264cbb315b254d428387b909912ece56c86211723140cbae4b47887e473a1c6c38d079d2b665a38ad90d7e12c428396dc968f2e4456c86c5063a00e4258850708ca55d40d880df01b21ec45d98ef7224a2d1c7ad4ad9973227d45c880392aea0c74a5e8ad897673f8c40f901e97230c145cc86a50a0e10fc3d88ad90d7e09ec5c88ac6975f23740498a808dfb17e437e496f89be25ba208c52108211d9e2f0876692e704b44b945bd8bbe16f2568c5db2ca5) (q (ReplayFast.packedGroup 6 0x455476c915106de034c4c487db01361eea041c83708ee020c2c9819703264564841900b1e8e451c09d80c5034a1cec39e87210fb226248a8870f046a02b430983d92bd2568caf9934b0fa6411412d4083a482145c1ec883708ee2a9c54786d522b2420c712900b1e8e04ec062846b034a454439d83eb0e424554a9e80ad015210440418898906f20dc23b8825239e111448988c3137a562c15c810e906f20dca51488182f24212439d0bd0629217e33e8697293520dead1847715b656245404825938a30fc26f8cb28787452c22784531f7103a607483c2902304c4408481f81c60f0a408c13d1fdd1d1e3a390771e4241f47f989a320e10f0e1e195ba8feb467480f846b23251fce23580088fd7136c26a8a8a8f8355ac90047a38be258fa1e2c3c5157d1e1e1c7839308591e1607194088ee7248c37b43c5947a0b8c528407f878a2afa03ec07f00fa20423b3c5f1067e0f5201fc4d3007d1d1e3a380d1018a3cea3a3d077018e3c82391c263161d1be6669849119f11afe10e82ed2af91a066338b0d194e2dbc4448cc48ca71bdc94686050c0e2bfa309ced911423d1a2fbc673274916ee4e98ba48b3b396c72a851d1bb1166634b869916e5164e0b089128afb1b5c4cb45638f82148a288d74d1952132624c849119a111de23b915c88f711ecb74447d80e259c223dd473213e146c84d40d78b36035a23bd15b0a3a421222ecac314ae290c1428a8c8873286c50982851429106e2e285cb0c7d1036b908a5482bf1744335815f2499091e3078415048e1fc2201d4150c7d0fee62b83ff192d0f7630788b0875b0eb41ee8237047639821eecb431cc90eb61d3816f047308e411b823b1e2108e67898239206d0e9e37c8f9504723bfa1b6c2af1711041e083822112060b621b0c121074e0e846a543438b92170c708863a842303742c941b9870e0e0c320417f82420db41b08e4080030d841ee8000812f00e40dc84af012e53242e7865d09621a941a186c90b3a05fc11885070a0608440b2805907ae5e3ca8a42118f6217242e8866b0b8613b426382d906060c1431f83c111cd05fe0dc86a5012e19741a186c90b3a08442e485d10b8612c425785070a0a04fc0bf863f0022096491282ff06390d0e36292b28373002c04b85070f6219a4352865d03720eb204bc343012e12c4257850707f6220448b43fb8a0e0d0c0058aa0848f091c1fd43a9a53a563a1a1c03906860ea404b84b1095e10fc48b80590a0a100c283850307ae10bc31891cf059a483a201c4af0962025c1a183a9122e141426784ed071e141ca46804d25ee227c43c889b10ca2234435867d0b750d0e01c80970a0e002c25884af0f62100c281888b157a2a1c2698342875b2a1cb668aaa8687123c55e8a8714ee0d0c085847b081d0ea628280390752025c25884af0a0e0eb40bfc91704da34bc44d817f10c90eb628383a9012e12c4257827104de22721d4c039012e141c25884af0016100c1d483ac8807224449b43a98016141c55e84d30cfa0ea49ff88452352469c52893f7078b29441728a24875b33346658bd3130a24dc0bf8b0a875330145968ba1065f08642f4827d2cd5054626d9378812f141401c81510ee2025c276832f0ee2025c3d886bf0d8a519c01c84ed0d4a5124162831d2aea2d02197c64128c610fc56784cc858308ec71140978ee205441d6864128c60b040a883ad2d1e17d432084270bde0cbc04b83a925d212c435284af099e141c91283c50ce21b0c36f831d108a0b7c8d49263246a1a645b543c58d9221e42da43ad8ee21afc36281510ae6025c1d485ef0d4a0e3c2839449058a0c743dc936f06621d9c54143a98a0e00e4545409782a21dc41d4864128c60b040a883a92d1e17d4320842707fa17bc04b92e9065e12c4257848f099e141c91293ed108a46a41a183ad063a22042da43ad85be498c91a869917050ea63b8809702a24fb442587c3091e1a9435f86c50bde13841c7850728920b1418e87b926de0cc4085803c812f025c283803915490b065678b46812f12bc2588151065e17bc97480970c82109c26a86a50072123c2839225075219c4361831d05be2adc93188590f861d941608aae875300e4364889b0b69025e0a885ef0ee21ec4258859d012e13541d4861105da49d400891b28753519c2f792e90b3a079401c83a9021610e47cc8adf16450ea621c8d1c812f1dc435f86c50ae61a9401c84b1091e133c21f838f0a0e51249cb82c5063a11ec91287b901be036404b8331155e1a04b0d87f30fea1f1c3b582c0871b09f44864343a6924ffa199c27905ca594494e885f24c624d44ad432fab0200e4b3780391bca123c283867d27da212c3e1876515620b0608581c908be195cbab424f804620da0fbd3d51ded054601c800b091e05443b881f7049e067caba832f195e19fc9bc810b10961f0c3b2845f0cae0b02197d2b526f1093e1278b85195e13849bc827710961d94160d3b52ead093e1278507150d093e9ff85071096211451e87652352499c512824b05da5b02125c277104107de0058039196105460059666825b29941ff8a76823329ac1608ab081b70adc18e40d7ab3e25aa023cc0305c62e7a005c00b01ae53f42a48621061a0c441818d632d9215f406d8121006e152431084651bd2387c6ec96c91c9a07dc09c80850ee6101c0238ad881b7) (ReplayFast.packedGroup 6 0x441b683d107c325f410e96fa87a31a5c23888570e16470c63f8b1f19660a9c0178d0911122e221b6c69705de142c0b08221104a0f444be821d094a184413696650706095c2ea866104ea199c2eb836d11ba16cc12986c686db0f843029299138e21641b68d010eca13f21f0cc7f16b631e415788c087a311c442d88570e164de463f8c3f17122c7c10a886705ce38ca0c9c19307a200e425043d187a2064a1c1c397072a0e0a1e8c03911ba0a9c5b3944f19550e0e2d5802c8327064c66c8cdd0b320e0a0c9c6970326343c33f85e92932142c9f2419381a61a5c1c18cb308761a5c36a850b0326216c42c874d07a2599413a8d3b1a010f4658f86271a010e0e2fc867f1125034e0698382879f0d1c1f043c984da0f7c2c8802f0dda0fb432043b784da3d142d081d30ae62cfc3fd438387062fcc5ed8bf1179a1384b6d936687070e0c68b8b8910fe18142858c7e87070e0c66f8b8b04fa1a7c65a8de50876221468143838b3219fcb7e8b7316ce4fb421d884b0afa2e0216ad42b2b360c720cec0a504a9029e33f80a682bb211c16a4095812a59ca0a2c0a32402207ca1c83b70bde041e04583cc8023004425b410585de0b6c37940118a1a00e40088cdf091e32d468b867d1bca1b7c21d884b0f864762008c039020e04141c1801123c21d4c0a2815d073625ecab783cf0b5d05761c18105020e05148f0923d2402022c17787d2828b004427684c50bde057434388e7247a258c2f7850b23c20bbc1e4819d07a20dfc7b384b9004a0514a00419daa4e52a4a88819c8d0f1d4c8f0897b2ade0f420aed23d23c20044177943d167606740af86610cce214a083c03900220e0c0838686824753d46e54107820a13b42f784cf23c2142c1c180110f620b7492c835929da0f04900949f0042048c3878afd05be48d408388570e16057242fcfc314124212387c6970d2a335a343c7b10cb30b744de4105820a521c3438105071e48f41c1848f0a160bbc3e984cf27ca196466c8caf10be343a343c0110706142c01c870f0d0d1dd6011922304b51c3e24787b105ba26f426786598cb2064c32786970bbe327c66e877516d1196642b870b10b21f0c4d58cdd196610ecb7241058706004432c4005820a001235ecee320f519668f085af807213b413d814b021e008404f8b2087070044263838287930c740dc85b4870752bc8f09291158d0cce76e888122b90b567bc8e9d02de4092104caf722b906a61c7951282bb4fb49ac8caa820f345c58f833317e10206070978e803b276c4df816b13f5004625b81070d8a053c0d4830f06120c4c15b89670a1a05740dc86412e2a0f7c2da80112552196400e89cb11c622bc20a82e70146082404091fe82bb053c0d48107056e0c4c01c8309061e1b0c36286bd016248f40d5818d030a0e0c16a82d302ba174c4534383870645241e4870f13da27d42d7825500c24d4a083c18f020d118e7739119019a118a45cc0c7134502be91180ae8b8b17142e5863a914f19b44ac47758216327a343cd1119b2343c63d8caf252e4a6232cc04d04aa22e230fc65f0cca1b222b3c0812225118e88c90111ea244d44d190fe820f041c0a783170226480c97e4107820e086e1c180b0820f12dc188818d020e159c3a981a9043649d412a8ad32a86185c32c81e28793344466c8d0f195e2e1458e8bec8437041c10d84b7062206342b3803909da0e3c34396f6820f12dc0c288a70352142c10d84c3098a1ec4267850d0622062c45e84630c3e229418881070e1e0f243ba91188c3f198c351861f11d326e405148bd8c82164445c89e488c7118c45e88a5020f1b24058923d0cc2256408348bd914e0b72452c3870161118e33386a31172118a19cc9f7067227ea231c0b112b2041c3878204879333646878bed170a5144657421b87920c440c68255009a159c0c2821b114a172c23148a584aa01342b389eb04350f263d888a50622142c4538185031a02c40d58379070e06e44fa8c7b07922c6a45cc9bb1336238c4e58955111222ba453c039096d0eb61d68ebe914b061406f92890dfe55e4231c66508c51bfe2e285cb071e57fa231d5790cbe1bfc05843c988c62c9c11d83c8913f317c24e8c72897f030c25f4899a13e0f0e1e1905e911704cc09b8f80906f07bc0fc90e08fb326ac9b38a868fa7250c26647cb8f961274b8447cbac72333a309cc650932317a208c4110c251eee038806908691cee73b88eb1d551cce5ea84991795184e60d849d186504b63e5812c887310e45134593923640ba255cea70a423bc2040d0c104523b5203dc07b010239b223bc0811b69115636086bb0cdd104624c849118490f0e0b58ef4862b52a4216419b853a23620cac3c319b5020e23b80830336090c01c88dd01265a8c25095c5195616040ca944f05da5b1c566419b88ee034c04141958cea16042fc96d117fe216c154880b28a60c520c9d3e50ded034e01c88c2810711dc41b80831226034ca1e89f881a7420c8ac813b209a3d1c06281a50e761c849fa88a707b208d428b80d303361c3c8a340d3a09a420c7a380c50276069439d872127ea0f64453873d0fb21ccc39480811c4e389480580f31312045ca6a815b22a209f4976869f08d24d2c3c088c3229a20ac35684550955020e0418195248211dc0418195106e145c1fb83d9287a56b48ac90832016)))) (q (q (ReplayFast.packedGroup 6 0x11e15682a7008e1952156c3ed055a0a9a1a4c0a507c90b26570862b10b50ab657088590f861acc356898f13260a3c65e42a787da1a5c1538c03059226c41a382ac85930f7c1a282ad8f9a2f5a153c3ed15c221643e186b317ad077628583ed00c2036c0ce86970daa2f1c13c8c870a86228c633419d82a2212c3e186b3108a46a494c867f17725bf45ab40db87da036c67c84db00c22f9c13c8cf90cfe32a436f884b0eca5d5c0e48ce682fb0bcc1db40db80c20fb406d819d03ba34b42a2817c83bb4bdc0e58d2505ba4bc20cec50b0df2036e1f68061107619fc26d86b30f86212c36f40618a16067403080db18ea18141f686d505de058411081dd054e3fdc67582ad186a0f846538b1502162df40f382e703aa08547ca883129ca52f41a442ad8712478c2f587a50f5e585ca4083e3042a1062153c3df005e0d1461a87a7290107766788ca716fa09dc91f88590eca5d5c0e48ce481b7142c0ce80610a160fb426d9379108a46a406d86050ee6142c1f684db26f221148d480db0c0a1bdc34c884d0f6a07741ef8345005e52045a5428384c60b2a0eec3ed09b64de442291a90c0a1bdc34c86510c9e4a3442587650f86213440586ad0cfe136c5b2810b08be0774bab88210936127c0fa82b50ef21fa41418ad116f10a0e2a7858c81b7136c9bc884523524a341778c6f01b631c497b802f03963034144864b18d9036e91f8b5880c30ab403083ed0d2e058406d860505060b2415386810d661f343df83472cda46a44068b9a85930fb434b83bf0591106605286bf2cd90efe35987cd0f8a0d1c3d582aa859333142ae8c2685070a0c6658cc5119a15d465e42aba3c63142141c6970d0a042c3e68283068e349a06dc161055a018436a8965191e0aac06d896318ce2c0c21d868510a62d8206dc2ef182e0a2404d82ef02c208845b082c9094a5994308838301b50b265b08c8f1606079c173927e81b7026c4b2815f05de05841108c87039e072475695d905ce0b2458185d504da1afc59f818d01b646b2156c2ad0c0a01841f682ef2532216c42c885d0f561d343da880b0f861c4435983bf07be0d140179481184d0efe30283ed02c21a8c2a48ccb132a10142ef96531286478c2b98c27071e473c31384cf043a129430b934f0a4e5154a1c83bf24310ab603082ef05564bdc01781cb182e0a243258c8685570fb464a81a195c221643e186b318cd01861f6869705de146426d867f134e054442588450f8646a4359928d25321bdc2fa81a10ca6200410e966504da1afc12b818d01b601820d0c2ef07da1464631802f0512302c276972a833b142c1f681a1033a33e463b867f09b61b7c42687ab23c630dc654884f0e22212c3b2929b0e9a4b5c2f48ced0c0226cc4da86ad0a5633cc1f08b17042a5cb45bf82770496075434e844b2eae0ab4155855f06ce07242c7419d8342142c1f6819d1a5a327434d83470f9a334a0cec3ed05de0544426884b25361f0c359819d18d2331c7a283b708322c3a0cec2ef1236054442587c30d662134405929b0f6a136c6638ccd068e18047a285db080a074c30482cb07ca09840ce41a18a160fb44918cf9034231da315c7ab23c506862ab8151109a1eac0d08cf3005e478c61b41a182a2212c3b2884d101619fc26d89b3136a1ab42fd85db080a201cb77862b0eae0dcc0fd81a3034249f438b87db0fba129c2c6888503922c5cbab82752cc9248e49182ef0a161be497b802f03960a2462e864b1a491be664e83ed1a66101428c8de519a61be42b1c5630d65248e28583ed02a2213442587ab10161f0c359892307da058426d813f05de26644a185e923c630a4b98838f005e33343048405043a129430b87570baa50e41dfc111033e0efc2044609961e182466687232c55248e1f6891b82a2212c3e186b318d11f3635987cd1915243633c89d285fb1a3433982fc920717b424c92eb24ea15cc1fe89e123611c8e3918ccc92033344ba784d51fbd23ae26a84d91851238e36b8c5b07a230a245ece5307a122be30384ba8c4f2c343138cbc914f4f542aa827a851357a49ea8288910b575c673420b841644420beccd31a5a10ec34d8c0919a61b5c13c868502f91ac635886f689af0a7426b4881814656ecafd967d00da01ac433c6410c1616923bfd4e10efd214e34b88528d631a5c358478d88761e32429c60705ce09dc9bf87d0882f1a1420b43d3884617bc1e94847ab3a1b3a41ac2770bce21f23aac277109a212c422929b0eca46a47a284fd05365a42387c69916f90a2605080a3287a00840348288845f177c1318215045d1bce26f83ae8ddb160441a44178a86072420b46b18d1a1a645bd4687a9c257a45634615a6b6496c1d744518b0211422cbd0851dba05ac828434f8c2a0d3c2cb962e8b5f19cc3584143828651022d5c97712dd16665f588448afb48ac3aa93bc8a8f0aa441043d184f20f42250c075122e1652238c43b04ee1a14b75443dadfa2d621f6c4f500210f4608596aa86db151c21e882a80231434008419382c2064a069c6670d95004606980110486004466f8d17196a4fb44258cb508761b4c5c5869f04ee34ec68142a7843a184413690a512c5064e17782db05a61984942401181a60bbc008803905b60a9ca5a8cab0392073c86240118326034c285801119ba31ac2f4867f0c0a1664a4c40118a16) (ReplayFast.packedGroup 6 0x64c5f14157801e00e401e806119ee003c01c803d0a1631cc302887f16f5018600780390a32026425b819302fa00f4285806102ae31da030c03d001e026401c85ed02b20184915885b10ba1eac388816107fa148c8f1841082c349d40b0406182b2146461b851100c10586302816107fe2eac575827903390586915885b0c0a146425b91971c96104424e96d70e65041661893e3194502661f68099007a003c01c8ca5021613542858c731576101428c84b7020a13a40af8fe2820b1464216919723323f7426394e50222044c82d909b004201a40b5809f0955026628686ad0a3212dc01e800f0a16026462f8c71113e04148cb8407181a13a40af85be820b14643dd842d022613a42df40998d5a146425b803d001e041404c840509d2057c2df8ca2820b1ab428c84b7007a003c2858161071e13a40af92cf273e04142df865f17963284651957908a105863568519096e10b48cb849d0a224ec4915885b10165834650415989b2135460d4099880a4f02023d19d1fc23bd4263816f20bd00f6286800f00720fb428c84b70342011c04c8abb007a132466884d50d661f143d5815909d2057c480415980722aec1d78c5a807b101401c869724ee0b2401e8c251316261c274810519760a3c5ea4099801e00e41f68519096e0684023850b0132090c0ac84e902be16fc41d4159893214642169197080a0fea04cc69107da126400780390a3212dc0d08047245621643e187ef0d6624340ac84e902be48ac42c87ef121a217438881a3013104160b0810483470ff4291852902da05e40bb8e7f2be63dc204cc4e902be2db420280992b0605dc7ec4159893205645a441a1801e064c007803907da011c0d081bd03461acc21d87c50f7e1eac8d491e3038a1b5434b922b188e2ed413c8416838b312c5db854311c5068e01c883b0daa18140d18bd5184a32ec10b91e30f5a1c720d1c49902b22ea433c86911206068a0dec4d911d613545d496271691068e614879915d10686007803907da146425b817c81b7462c2359018808f143402383ed001e00e428c84b701b605f6274838f02be4b3c32f91cf2af211ecaf98ac682bf53840888445239d036e28583ed001e00e40af8519096e036c60c8c1518162e9c36a84d51179036e285800f07da00e40af8519096e136406d817d0d0a1acc3df91a903421a440d186d51206394c37b83d12e45068e348843b17921b5c13c845b1911068635987c90ed61efc8d4810b19362f1436a869712b609e44318b0111460aa4179826d2d5a362a0bec03918d22ee463286970f3219e44818af882bf124430940db89b2146425b842d01b6325c9d78abb18c62f0c36a88bc81b7146425b840701b606f4309919681b713248cb404785de003c16d947b23be491a01ec4d50922158a007c50d0a16011c007803d07da31d467c8cf5245621643f78cf50cf21f2c4e98b7c807b142c023800f01b600f41f68151108a46a40be8157ae722eea009c1c9002500f61f68be704f233dc0a8884b0fde1d943e1867f09b614642888ca902165d5c22f803d0c9e16bc2a78ce681b70fb40a888452352036c0ab815f02fb1814358415fa51a0bbc4a88c7318de057c34696d10dee31c430385ef15f6597410e84a504da50ec483415787da036c0a88845235221343d581572456478c619415787da036c0a88845235221343a68c73181a1a3437b85b9237a072463640db8cfe054467b884b0fde146428889d316fd003e28583ed01b6003c0ab9729253221643e186b32e3e2f5a0abc50b07da036c007804702ae4a6442c87c30d66333c33c929910b21fbc24c89d30f861acc5b7415989b235420abc3ed193212640d08c9502ae1a5c1f086b718ce1bdc9c986b282af0bbc1f68519182e1364144809b096e356a06dc047001e34d41f684990cf2334c35987c7107a16ea030c3ff2526478a007c0470a160fb436984db0cfe018434b89a70fbe054442588450eca1fbc8d491a725324a3437b86fb0b72181c06d817d093246c435a89d30a4a148c15882b303460dc459a82790e6e0b0c1b6815702b205a447f88cf00aa1c54404800f038a162a0becbc52dfa2d7a06dc67f02a2212c3f780db109a4b5c26d82bd02fa12648d886b513a6149429182b105660ba40d183710f161e442c5893b119e1c620becb0107c2305400981c91909036e55d849913a62d72030c3ed008e054442587c30d661fbc33f8cd10932274c5b8404780c2036c023817d17ca0b7467281dd162a2df417982e32b8d07763878798833b0b941d4965082fb011c06d80610a160fb40a88845235205f430286f70d3206743b992f70b220f7c9a582dd0396453c862915f0a9e2dd20cec50b07da036c0308047033a05f40a888452352181437b86990d5a2de40a8884b0eca1cdc42291a90c0a1bdc34c884f0e22213440584db0bb61014568947d0eae0b2c1b981a303f62d9446d884310c5067628583ed02a221148d4817d0c0a1bdc34c8b3882fb19fc21e8bba808f142c1f6806101b6067434b86d503ba181415382790f32011c15682ab0bde05f481888a282fb3314586834702fa0bcc13686110ff649d43ff96e307fa4a841a442ab87da1a5c3cc8279033a0aac6288af502fa0bcc13687f905ba1d8c6248745062d0aae30283890aba0aac4bb8d1c855b0fb428c83df068a1f3458682f30791)) (q (ReplayFast.packedGroup 6 0x116c007808326d2093c05681bb039a131cb02926b05ba1e8c19e823f074604dc1a682431dee449411490d88487146c5df423faa6a1ee20ddc4c70996003cb028117010649ac056959b08b606a63b382dc826f467477a817b1fc1045e0078083047e045c0d481bb27aa17bc09b8316837706a420d81bb05ba13a49ea41bbab1a1fc49ea41a981be49ac1da8daf2b1a10540514117847e003c041926b26d2090c2f681172d4647349428317098a196c32e81a910ce22c20d4c00f26d249ac91280e708fa0b0430783eb0c5a16942b8825103760dc20c9c193105d045e00782430bda08fc041926b015a06a41ee841b068649d428b958d27a21b9c08b8141091650fc2804117a4ea003c1d4811703ad06a60078243047e020c0569225029e06a426784e908fa140c1e142ad8b1a0ab41b1839303f207cc85f43c38656011a1c9cdb508ee01e474a4363a0a63b840b78fc6855b3c54734816f1e0106a61f396790cbe06a4266839308f90aae01181cc84870b7411f80ad00c1055eaba8156847f020c196823f098e02b422d423f801e5814041926b26d202b418282dd0bda074419f823f10ce18fa11fc4cb098e0f5431095ad1186126c1ed824309b2135452d41e3aaea0d8a041c083047e131c0568ac6810708fc263800f2c0a078c281890500364a44af995e900da097404182dd0be20cfc940423f815a208c0f1823f07de0a8e07187c12b7508fe11f80ad063e0b74151827a847f078c11f84152b7508fe0f1860f1162249a0f1c0ad03c6131c11f8ac6835359340d4423f83c657cc11f81e3098e003c28b831f001e230c294847a847f003c0f1831d063e57cc16e85ed026d078e0568823047e003c28b843f03c61e1c21683c10999078e11f800f0a2e10fc056892703c60a8e27480a300da01aca9a85a906962aec147851307ca4c5a11fc0ad1046003c28b823f01c6028c6d78b46847f0c7c0078517087e106c26682dd0bda13a44404137a4ea0bfa09ac513026a04da10bc723101e29220f1cb472d01076614d8a12815b538405641b3977a2a82056d4e50159045e17f808d0546118a056c3c90592479400786130222044c3d88027004203b403781cd015a26bc08b85032c26007455d8105051e4c5c9d783c2822f0f243098113001e479416487b10222009c01080ed00de073405689af025201a407c831f0a2e02e4461847b0dce1c6c0f1823e815b04a4034806f00e20c7431085ed058216942ab860b0c7e566423e873907b2140c2f58225046a0944156811706560aac10b82670eb61d643a1872103b202b40d98f2a822f1ecc133875b0eb21cac3908a0f022d0ab619582ad0e8d184e1e482c909da2c82304cf1902d639b208bc11711aa3c221e4d4e10792473ca7284e9124d180601180272746027a2f5c54907264f3a2c4c5891541177e00580148823167c28983e5082116fe07281988b770c2c18183588b6316544888a9683bb07741ff84ab0b263c8c50784bf1fe9165604d8a668b1f003c18e8701243e1ec4a688abb0b0639722c6cfa7207e05bc76241918a920644903458b8b163a540bc902c8b1705b40b98ea4841702341054567801e5dc41a58a5115562aecae18a3c8acb0c6c4de870326ea4d5c05181232871158e9ab968f1d5205122afc0df272908fe11f8bae829305240c382ba8abb052415d407f801e01fc2b3454f94d62914b138a2e8a570fbc40f42e58872117417382e5145914a60058a3d157e589c5284009a1263e0c7918ff5267a002484a452585ba217a288d157222a18948af44c9806600dc7e944a58516436a251c2a121dd127683f849d208d127e39894c4893b05ac769449ba2863ed40bd8ed288bf573422dd15d1dba05ec7e14451a0a23f0c0b8915c887b1b4483f4419ab420782177c2ef102a402414f90f08823104498b8aba88235b545fd90a287ff12ac0b5859287f740ec7ce816f1d790f9629096a920bd0f860f281e700de24a20bbcfab20f605dc89243d19e461c9c839423f847e2d1409785211eb2448c80e88b922110f2632f86650cd25882160c6410c7a183c2174243a24a3d6c77b82c122f1046e046911921c208f47a04001847e2bb4000908d262e23ca020c4c7158d000611f80410002046c397872d0ef649f41e482b504861fda000d01720263c3c000901a879349f42518243232d046e4b9811b077f27f487f43a9a4ea0ea21b8c37103bd0ede2e391e88417082c7d543a98c7e190430596d2801f141c00743718b2a079a1b6c16b1de50d8e80f910b2286449445c8f5a86933fac0b58e8a826b0d941b59180800b1d8409a8827000a144a177c815053a0a6c7fd42eb8aca5e02164c113022201a4aad42c3853a1abca9f42b3a87a0952158c14919fd0ab681f816b1d890aae0f681f921d504de1b4836322fd04ce099813682af3b640ab904c854f3b44153817302e239d2153ce8f02f63da2147c093195d0a2681481711ef904de09b888b02623d7a121d5710dca0dbc8bf4217a07205ac75d41dd827620420e2c36506d645f20dec4b1095e01d20d1d04b1dae05bc7de41a1912e42020cecd471b95064e39d8229296505f6101922281ff148407f416184aa037caa493570ee9056607089b882af05bc7df40999f6a411c0b78ed280c341445028fc2807b48c42d882ea801f0fb42868099007a003c01c806102ae) (q (ReplayFast.packedGroup 6 0x28fc24c8a34812b28dc15788dc812302fc048877d016d01860e6835e806b0254a728035022e018204ac117006a165a047cff11d1205ac7f4407b80f61a4c34c8ac280f728fc3468a42808f0d241578a13148622bc5204035822e0004007807b04420254935936906220c3c0e6811f028200d4102809903ae0f6c0ec804901b20fcc3dc804727a25a1c10885170c22087412b808f0c82250c0d940478092045c0eb8001044218841f883f7076e48b4b8782d901aa199cba282350fa6099c267875b008e234c1b795b1202d076611086bf03be27fc04681d88283051c08792250502077208fc95302820edcb67811e836755542394095822e02540d941dd876e0b620d9c00105b601ec18a84cf022e0884007831d04de09b441191e50f6222640ef82c503660ce428b849d0d16121c1a486af122a18e41b181dd07fe4cf21b1caa5154e15f45384349944e2b0c4578ac086731a24b1042c5822e208c28187b11132003c195407b80020b6c3108117001e0bb41628301060a0c0c18a84c30666479424e86bd03f20d8c28b81b306721aac1f08349205e01ec1e843498692182445c903b02d63af21b1c7f109d90ce6344866e8667045c4114315822e2c82160cd911ae50a4622f877e822f131c08b428f81ce482a08bc11708be0ccc08bc4c7022e0c3c00793692b9a000416d849b03a255d45978fe2847f237450f8aa511962a7211dcaab1aaa2af211cca1914f629dc53c88cb14e5057e2678aab157a28f402b8277118102b646e8aa1154a2cf455340838b26417a031d0ff13fa4042004d3350011000604180ad00020b2400780630b7e165a000c08323ca018c007830d06220b2405682dd022604443d8806f004e03e40e6800102be26bc24e88992c26245435788dd0b2a12aa0afc4e902bd00062228021004e00a4094806900de01c41888303061a09b436d80b7175e2c8444c84c509d21b9c19588f1067a52242328503093e120c3af85a5062a1e6cb3d8000815b5384041c063001e020c9b483130622039405692010046073497e40ad80c6020c188806100c6568c0564191a2ba456c28d9156815b131c03180830622116a041c08310be020c045c4c70411020e03182dd0106568c96895fb01160642041c0411045018e00780630106157ca5e808300c6003c056937501464d5c1b189bd239a133c09194390bea159422e840d0bd212ec4e39710844b01c403982ba8353472c3754193945228acb4a8a2682af42347e6816920ad04de11c83a7046e08ec0b48f1a815b020c5c38062812b52f4411408380c6003c9b28063297a208c031810d098e020c187845a8107018c086804080c7018c056800f026e020c282926b283e0254284954927aa0094011808b06aa055c18b82dd032313a48e592ce82af003c9358b5526d20c1417a95b70b4e0b02056c0ad099e020c284800f00c649ac09b8b550a0a507c9b4809502ae4a942d394e5067208fc023415780c6025418294e500c102b60418509001e018c935813716aa1414a0f9369012a02b418b92a505ba169ca7281d102ae0ce48fa823f27a20ab20abc65b0cca2c4437540ad81061414007806324d614241f38355026e2d54a0f8095060a53949a182a7067202b209bc00f00c649ac9b480830c1a04dc06f8563014504de041800f00c60254284813702ae0c5c1129225286211f20abc083012a018c007926b026e18341828157076e22c41a1920f09d9055e0079369244a051c0e88192826f14240078137062e42ac1128665244a473c23e4137801e0c1438096a302ae051c09b92250835018e18e819105920c7c031943101060c7c38182df0a1206a4031819104ba025416e80a301421ba42b3952884bb0f04216423f95764ec4147419180c6130c26281a9012a020c18f831d0e060bd4380882305ba1ba4373811302220644b1089ad0b1d06ce05f96af0179018e04a9289001e06a404185090a0a0c7416f870305ea1c045909407103e018c1c786ff00d601a412e812508f609ec30081df0365018e944881f099a04dc25b865f0cb223dc23d92cf092a018c0498485069906ee2c5905d06da42720d4c083063e06a445582dc8353020c18f8225063a1c0417a860d012a14242828385035213140dd83c11ea906a6944881f0351089630688b105b906ee3198823204606ec037811283770e141aa8ea90baa28343f041a9873604dc1c7841b08fa044a09bd289099a197cb10409583760254ae684c7020b0cb422d40958106141400796050a1206ec935951f2b9a4da426384cb060a4a9404a85a7065a003c9358b55283e06a45798abb020a0a3c24c8136812b4da418287a9049e4a940f3860d012a55d4148843883770c7c007824f098e132c0418117010e0c7438182f505ba02841128da316ed068ea708ac6812b17b46d18094822f538402040ad9576068c3578944810708fc0dd8117001e020c9359369015a114426284c306e2018406f88bb0f7250f41608e110b4e0ed42b0935728724f52160c51105810dc6228942900c108fe0dd8117010602b41b882dd047e31f49ea423f801e08fc93593690752133c04c80470b520e4a1dac47310ee145a1d4c2a70b5204dc1c9c33915761abc77c906302de3f921b8c00f24d6566c1b1cc7d05b906ee041832d03750b06b418aba84a312948a2424387de2d520ddc4c7015a) (ReplayFast.packedGroup 6 0x4f608f86630cba1b2c0079394817702ec02bc2c100ae4a2205dc0bb1b5e05aa05dc4c70246531432e86630d961b1c08f85d10cd604f4282850706020b6405d413d8246239c33185c9027a05961808704827b15242a59551023e004428b943d016904ee09e813b1b9105867278dd2823f05840b2811e82d7131c473416582d6048419881930a5a14cc48494ef02c9064e0c985d102d619ac16b865d0cc61b2c18082d8832b5a6c510419382c2064c04394f90cba198c36385c90b86568c31f9771252105ae32e81b30cc614b436594bd0cba06cc331852d0d9606540b08123061a06540b081230cc619740d9852d0d8e14bc0b585c90b8618fc16e97712b22028a0d9c19502c2281a0cac16b098e015a0c9c6630b92152432e86c70a821b2c1c28d7d0f0a1124993416b82c2047e0b5811f0a5a239c32e86630c45047e08f8d3f1baa05cc6d6416b82c2131c0b541878a3205f627d83ec82d70b04331865d295e043436541618a6a197433186cb02d614c429b830f02c21ff427884f32a3e0c4cae68121066217242e885c30c7e0c24710825b032a085c6ff416b8ba219ac187830905a105862e7866915c9057e02f8059086d056e2848354829323740499220822f006c08b412f8ab22692096c05f00ba3aa208fcb931b7a05e469e411780b6043a05dc0bb1c6903c677390cd0452446205fd057211a05ac7734099a2e614848bb4095825a1622048c62f2de9020e4f8829d094501de2f7942f29821902023c36f0389000602380011c59015e09083312bd257cc4844001808e015c2e8866b000201dc16c8301059215340e7977480ef0b1cad1832d022e4a42023c00100ae020c03b80470fc60244330922f017d0246b5a82d70b9a088c9ab81592a9251b203bc04705b60002023c0570592011c041800124de50dc04c8057001e50f415e8095078e0f0408f848110be13249b4855f01be552445d87b9036202440ef80f300ee04bc8ad812915ba0dbc38a87352c26057c4ed89f701e2056a08fc057008e020c000811f01c22c94185885e823f026402b809507960f040238083001e0edc20186410c16217c93593690b4903ce41b85e4817f4f54056c0a32bf651b204ac4ed0131011e023809900ae000400782f1012a1c1c2aa818707720f2cb2c81b3116a157418e40958106000402382f10442015c04c8daf001e4a940a081b3012a49ac9b4855f062207342d3815f13ee160c12840958002015c02382f1010605040d98099254a36bc0078095063a0894992834b02bd02560008057008e0bc40418141036602649308daf099e003c0ac861902be08e404a84050a25011e00080570132020c007943d03b20884023870726d2157c06f8311039a23a42fa922302c2082c0c94047817e076402b80f302920c34164800f0132057c02b815907820f1c2678083087a055c056807b023e0a740238617049a27c485684108293076402b831d0292076418e80830002088402b8099001e50f40ab882726ea23a42fa817d056604dc0c940bf8132015c07983c1001e56fca1c860b017e49ac9b483112e1d02fe04c80570106000400782c9287a1afc26781bf061a02fa0dfc09901e6015cadf94390c160f040df97950c81076600082ed060a0c040dfc09900ae133c041800f059202fa079c05700020504176805701464dd42aa93d501060264267800f017f10f4023c07b008d02660798083000202fc0df80f30106015c000800f01320e2c0ec80e126ae468a0ecc00f010603cc02b84510e0e52f418f41bf80ae020c079800129de244a079c00101e60bc4041805724c205040d981bf25a20c4485e8021021e09ea0dfc00100ae03cc178808324c2088495281e7001e50f40df855f01be22ec0f141bf863a4dd49008021264209ea0d9c60d0bde207c7bb863e82834f5405195fb022f4dd418e40f3801e000402b8083114e026429583d707161f4c18280b7859209ea04ccb470a2d020e02b832d0105025611f8aa08107015c0418b871299020e0008057058e568ca36929080af015c33581170002174416b82d9060a01866a98dd902d6370202bc035022e0004007806101064da402b926f26ca02da02bc08329ca003c01a800105b6020c1878311022e01841109369040a02640eb8057012a087493082d900f619b4140935f01e6133c08f829d1d163fac0b78f64823f290c52085f9097503ce1c184cc812b077c497829b07f5020e08b800100c200d4041926f06b20b4c330866705024c649908872811f023c14e829b1d0e3f9c0b58fec811f023c14f8eb720de05ac81b4083801e00d4000811700c2208c08f830d093a025404190bd0225020e41191e516421ec444c849d057a08d410e82d90cc2199c98c807101061e5c1f78140810704f41ff8ff50106423407984d68283016c03882d50ad606fa08fc11700c2208ca5e831c80c3045c000800f023e4da4182830b286e018208fc001022e165c00782f100f60bb416d8301093a5c0c02340bf85e24eea05bc317012303941394035806a188408b8001001e527417886670d524eec930822105b2171c1118091016e49ac9b48311061e507c0e6814106560ab205bc001006a045c93082f1293a199c16c85c70d4e4eec354860d066602dc18682b10c7902de8f28117000208840f3800f093a1ec444c8095016e27c414e83be816f))))) (q (q (q (ReplayFast.packedGroup 6 0xd5405c809f01f204a42cb804706064ee485e40478f361d44a06875f093a226435e83db008e503c23c9334824b2b0c1578a428247299c2008a78815f1c2c9bc4023a79a02840518255004602ba090ca4105ce28a208fc85910ae1f0c38587d915322b041cf8a8a81c72b0c5358ac5153620b454640d595762a5455e8a87105a2992069c68d0d2e2a5a05dca5315822a249148a26812b131c267809505da02d60a08822812b01ec06a882302820b7c05d80950df50016002821e810f198406940058be60012042ca7b153228a45208889156d001628c84f509de13c400284c710bd0026535808515190016afd80b5098e4f342b984cf01460284043806d00d600940118355299a488c2d193f10c2e0024180800481ab28ac5358abf0c2a29f205dca5b14ca29a42238a2e80131d440998761001208ec09a88271eba300404681f3032902d601b9636812b216c42b87ab0e164eac55e83af14f5021e09294d7024d021655889b7158901fe42d885725ae4a6c385806f23762a4455485a114e501be54193591515018629b824280a313a43d14045836e09fa01dcb37137900de022813d007600dc6d19574807700ec01b804502420cc4484853f084601fa01dc13d006e04842e485c300a214fc01d863b036604ea028c045006e173c944957b2a9614dc030845a807700ec2a4859f006e14fc1c38342806f00ec09083310a921534028805d009a013c0968037243a375c4e881cd1b9900de028811700a2016c02f8037008a00ec260812f023e058428e897080a3014402281210662242429c80e30305014601b813d00a200ec2a4814909b201ba028c13d00a200dc01d84b72a6a4dcc0428dd7010e39242819656810f00ec09083a10a3e0d32042c03b2efd01be26a813e80a3011401b803b0a9201442ce814880a30144022894a80a3011401b803b02420cc42a4854b0b3e01441cc890908421bbc6be978b16620d5c2ce809501aa23740498cad18c2390c19187a1068e021419b8dd280a3011401b8da30b3a209409e4037810e02d4299803b025a013c0258519008a048432e8dc5025e00dc21181650176384c02884dd066a59e44f140518036006401d895f131a15dc4bc4037825e00ec096804f009a012c09086630b92048c0f5803700de4b342278e3d134100de0bf8051024200dc7288da902d63902097cdc5007604b4027804d009601142a48e571bee38fc230812e816b021c02281210662242409e80b5032653bc1b04193807615244a4893f0aee24e20b2c04f009600ec0968dc50176384c0268549129224fc09f84931c7902d6024804f016a01140908331121200ec0968e491ad20e84718892c810f01146d18086827700ec0b296c8810f04ec299808682cb00ec2a4857b188a23ec626413b810e01140908331121200ec94484ef097a52bc09d413f8076152460f407f824204f40c9803b00fd04f60228e5a810f0114043813f008a1504211842b008a4a2409dd4090581021e043813d008a04ec0869288827f5384944413b808a00ec2a4859f1cb6534409d413d808a173c2e1854b02ca580a09dd71318b2137c66741239b8a00ec096804f009615244d489d713de23ec7094045808a00ec00040d5827637ac0fc8dec808b14bc2968044810f00ec0908331299601feb64806f807615245fd806e808b139c298804480c30c3c188807e808b131c022819d0592131c030406f807615245fe4061824601162638061007617242e88045297a01fc5ce80e12b4a2b9c038806f068622d4181825e80ff00ec2e485c30a9218fc2cf91e6808b04fc26385d10cd604f41cc807f010e146401d8121066217242e185490c7e167c89f8abb29a2536c71b81eb01aa01144ea8ddb1bf1035601d85490b92170c31f859f227e0354090803700aa1ef42098e4c827f00ec2e485c30a9257ec31f84f309ea167c09f913f00762aec2a48ab3157a2a1c4628aaa83670e847264193889e39520b5c44f0ad1047e08f812082cb27049444097895a025a09ec2dd06060b6209dc1ef03da37f208fc44f08b23632072c489024903560428dd101aa371a05dc121126625b419a899e812b04ec70d8dd2810f04841b4836b1c8901fea8095028077047c05d803b029e01fc007922480ff02ec01d814f023e01fc072809480ff047c05d803b027a021c2e485c30c7e00ec05d811f0cc6174433585490a9a197400781cf26d21ee4baf89ed01b21b24184932305a2577c03f413d829e037c04ac00f0361021e05d803b023e025c10d80bb023e025c01d86630cba021c45286c8810f172401d86630b8602ec08f83110c7e021c22180970a92152c527854d0d8a52ec89f8d751001021e01d80bb023e198c2a4865d26d20c3cbaf86c8807702ec3d8803a80af025c25c403b80ae05ac6d78095001e02ec08f803b012e022c091403bac76198c32e803b0d9202ec08f8121066204f404384c723c211ba09ec123287a234433185c902ca145a01dc03b012b1ec405d403b801e58ec05d94c7023e19a409e847f012e205c091803b098e267201dc0bb070e047c33185c90b861974a7793cd0076234431f9771281202544e4413d8176047c09083310b92170c2a487532ebe18fc09e89092bd24a2209ec6630b9257ec3248517098e1c14181812281773864a5e86630cba1b2c05d813d00da016407389752201) (ReplayFast.packedGroup 6 0x34c4ef890f0846171427283d300b6017402f808081a7243c21184e50a8212cc2e283d30bde0f3419f802525a100fe15083752a4900be0df84f30a0a00fc0ad830706060bdc17a82f106160b7c069875323c223e4306802e81a7055c3678573235e2502017c03904fa0984a2b8783253a1d3442881d909c600bc05a80d30426419455784d3150507660378969155e19f459540d3943e1f9c54f403f85ea0bdc27980d302b60b7c2f48a37142600fc51941bf89e60002069c30305ee06fc3068271148200e427985ed12fe034c01a41bf85ee06fc01c8a40837f13cc04982f7147a0bd4181815b037e176451c41bf9472290451f8a3d142616042a186d704c208642fe8629103a20643f7839d146a143c518969d22ce28ba0adc2f705e228b4183830305ee0bd4178830b03b6056c0ec816503ba06fc52841dd82ae15020ecc9f30a121e5c5288a4b22ae101452341bf895a00520adc1bf03b6480c178830b05ee0c0c183815b23f609bc13881e103b24e0c0ee41d984e2076c0df83070d9e25ac35086cb06163a8417b860d03b107860de937103bb13e4526415b84de09c430685912bee0f7cac2824906f206f4015815a83b70c1c18182f705e2294c157912a8127024c46e41d9839a141492041cd86060c2c4de85bb027704ecafd4093812606720dfc2f705e206fc43741c5917e0a1445641bf85ee0bd413081c5037e21920e2c2f710d506fe75c87e7111906de24785ae836711b4233901c824b46442349016815f0b6cb514089882a02bc2f7838f293e0494044850310a906760078a8081e301149e680f081731afc93a83e9017106560078a5c83274a34400418392ba245c31f417f83921bb20bec6412a9a0c7a0b5c67d05f10596296800482c308645c641598bfa0a0a0abc847063d001627380048293106442f414594aa2b042c28a8a82871a6c1e740058a5e001209fc307061a0b4201bc5450432212201ac037006904f601b9632827700dc0ac4137806e050a09ac03711d104be01b8144825b00dc22a4129806e5bea074c03701d1049601b8246824700dc95d4121806e220a08fc0372421034e01b95fe817f00dc12240bb806e084205cc0372cb902d601b920e815f00dcaca40ad806e54a2050c0372889027601b921e812b00dc04e4091806e20ca042c0370ba900162728004808f09dc518401d83b60902004ca4714f229b41428a30800b13cc002801d030e13bc0044005803a131c0488004803b131c002801d008e149200ec187000a131c04284f1012a13c42778187099e042400e8129157d02160c38331010a13bc05680d30702028419e40ad950e2af454a85e90f19028601280a11045011e08881130052011a048d4650d9e1904186813c808f01c419e401d808e0072042c0e30702408c19e400589e6001203fc43b044d001628c817d09de01fc002800989e20022010c12f158500262678021010a09b493a86410bae15cc09680090122271c2be85b914da29645d68a728123299c54489b7155902160488085081a15f45368a192452291a048cac5023e29aa042c0bb1585008626384cf004202d416f82ed015a02441818085151a042c0574021822601a4088802101721afc2aa8109024a04d405780bf09a204842be9755024629ba09acac318aa02b2092c11300d2044401080b90d7e155408482df0b2e0c0c0568085015f2b145358125106a290a042c0850c1618fc2eb85f714d22abc3868a8a810b04ec04280af10ad04be5468493153502b65618ac1152e29e42cc9378812302b40f0407f89de01fc04884f1025b2a2c5628a7b14d22abc52a83890c0a16aa048c00500fe13c4263812f025a0214562407f800a133c26384f1098a04d416e813d0ae6002403f8a4514b6204c530407f806e16442b9867f0bce01fc09986e30c0a213442281370426024418d82df0ed104f607186412bf60d6209dc76924c6181c511413589e2131c267812f026a296c5178a5914d6298c5308a5d0eaa4fb209ac12f025a04cc2f3867f0dc6047c426884b108a1d343b291a90c0a1d2416f8135026e084c16c82750a8e021a09bc3890bce1b4c43696170a862aa209aca1b13d22a0a099ca6d0e1a29ca097c5910b66561407186410cc20c34afd85bb05a504b6136821d0c220bb432082570442094a08fc5e7151a2ac453e93ed01360cd41c483b0804714641f640058046047c002812d09ea13cc55f412d8212133c27a84ef09e204a655d8abd150e299454a81232d09001608f8023000a0072091c8452352212c3e1883f253229b206aca97253229e200ec4f5098e13cc27784f1003a29ac5618a9b14fa0354546401d8bf2133c0898111297a01a4010809f003a226424e891504c21abc56081230595047e011800501c752f436740d5892610048cb4023804603542798abb099e13c40078abf157a15f453b40d5800a131c0694023800a13d4279802281a70d2cafd88228047131c36782b70046217c180830d02ae0d2c1e24023898e217c41183012bf64f34011822102ae0d2c41381df026e2892002c00509de13cc27a84cf0ae6038c06a80d3023e49da023c57323ca044c088807100d200a40108355013e038c267811f01aa5b442d8400589ea00142638047022604440348021013e0b742cb404789e213bc28c84c70d5a47940898111297a01c403480290042)) (q (ReplayFast.packedGroup 6 0x16402e805f09e62274024889b006a2244005887b15c2215c385871280930124263801b09e2002c028887a8093016c02c805d00be01240c384f3113901260c3804909e221d2024c00b10f600d4448804f009a012c44a96d110b6216494d87ef2ac6223443c804910824c3c2b986650add012e005887b006a224443c80492b22226c570812d02d5012643c8117001621ec01a88910036016400c809f10e2137c20080db0a621022005c4ef001e00fc01a88910002045c024801b0a0a1a3c1eb800b0a06131c43a84050341012602d805900cd006e01a80490036016402f85030869012600d8049006a0164027804b00be14cc27b86cd268e10c200dc10f001e0124047801b0032023494a8166811b0424046410f811a139c024408d801e00d402c805f10f6224402d805d011a22740088ae110b21f0c3598878811b00d402c805f09e6142421a4049821e13cc087814909de0574432808f009a0124046812282bb023c026804904aa098408784f309de048e02d805d00b2017c0a4889d10f61a5c091889b0bb60ff40aa4149830e043a091c10f006a061c448410f806a016402f8435021e00d42858890821f00d402c805f086a142c01a805900be10d40878509011e0ff402d804d0092017444d889d10de04b42ed85f90c8a0b2c8e08864821f00d402c805f086a142402c805f006a10d41fe803500b60164024805d00be003c448803f113622742fc84db02b20b2c432826101a5023e0478197021d047e0a48208821f00d4448810f00b6017402c805f086a023c284889d003600640b382cf02be0b7c1f791d3023e215c2f8870b11364c2c443410f811e065c047803500b2006c00c805f02ce043c49084f10861043e02d805d00b2017c00d808f0032059c178889d10d600d444882df1136111c43c408f811e016c02c8109031e06c2084c537011f016400c9201011d036e027804b01b64652028c11700b2006400f805f067e4804028804f0092012c09183a312222efc496817b081d00d6084805b00b2017402f800f113a003c01a886b021e04b62708878821f00d40249379108a46a40d3926710de1afc4324109837e13cc01a930705be0424b76823110ca00fc435886f043209f4b3b8886821b142443a4011802200fa047c117104502163068084806b016400c808f021a00e4057920109ce00d2047c08f00720432047c08f113614340968a10821b003c44d408f821a003c4358059003248040bb805d00b60aec00d800f02ce043c0268049009605e4177808f062205741d681c482bb0b84432408f809a012c047815c82f3016400c920100ba006c007816700b6043c02f85bb05fe3ae42d288aa82ef003c437410d80b6016400d801900ba0434136861105e648040b38177124a23244588039123e043c15d82af10460a9c29e81b082ef04240bb8a1111fa00e45058285133105de08682f302ee00e444d417780020124136804d0c2209642e985c70036006408682f302ce04b427381a882ab17e459941479ffe44142359108826b1bd45708192825b23d4b138924824b06cc0924123809e012c3fa410d809a0124b4c41098c1a3ae4024805d04da0bd499140f5825a33fa079c5fb2c5503b66008abc81c71a14b0540e186b6508c36340d78a620592069c61d12ad026604c908c818304f40914079a3ee000201fc093153a00e401f884d10964b5c3e18765033a00e4552867b09c207249d0810b052e5d5c2b982a90cae58b436740698112145a01fd30b154900a606b907b01ea400407191230262003c070803f1f56051c3838199244a3b2406c91211e820dbc88a830f060a444488c8b4f2b9a043c821802901da12fc46c82c307b210cc39691272b5e03cc100403fa22a035c83d80f5200203bc019800f01c24da40719123061e0c148889119169e0b0c0cd886b224e1cb414590b9018201a406980d720f60c3c1829111051642e40848ec9021a448401f8f412b5a075a01fc0d720f603d480080ef222244640cd872d0e4a01e4061803f1142438411a81fe821b035c83d830f01ea0c14888900101de44640cd828b21721cb40719123006604c4021836f019e49f40e580f281831c9400780d720f60384935936901ea400407191230262010c91281b12a42448406080d91d920dbc7a0927d00f2548c45080f3223e08d40da82ea81c7035c83d800f01c2053c07191250362037c3d884c703ad038e06b907b029e003c07081b101be3b240b9817b021a410a06bc0d702ee410a06bc0d7224605543d889c281af067c06b80e3098e1af2071c0d7001e03840bb904313864e0c80080011b5e448407f846508d6447c24780e302f204d4034811282f315841fa942282ef131c06b415b8d5a0002086d4af1f55040e1f880ba81eb038445d80f501ee037c0eb40f581ea50d207bc0fd03024d7a070c10301ee0014070410381ee14b407040f78a6203dca728faa80e701cc0f4835506421ae207bc0f7208605c489240f7ab9a3eac298912502f60cb476440e1a0f6035e892819f02ee05b40bc911520863b2408680f7001e2012069c2ab2401028631c85408103408c1ab4023810213ec011808189ca17bc21180a12e32034c2a080df010206b406b40a181a6020421185ef095a12d41c7971909ca0ca406b94ab099a0284070810302f9055e350802f2155034e272888e8103) (q (ReplayFast.packedGroup 6 0xe32034c069155e29a40558a2923765a8497640698cfa01a45308a21149a179c0b040698cfa26dc2f08a1702c2291202fc60d046200142f7968f0c7e166c21380190ee20c7a02ac27d057e1e0c3c0929b0f8601543598a930896287202aca850896286a026d6ed046200e402a8a54805b08c402a400582ae003c137802d000a0184138805f00d10016026806104e209bc02f8005139901a6002806880cb0c5c0308318809b01343d8806500c200ea032c07100c22b1c181806104e2017c4a695fb00ca18bc30f91ce80e30134137805f0296042402c861f0b8a52bc266404d80c2017c367863908f609c41378005005a0042002c04d000a0284367402d805a017e1868030805b09bc13880db04da018436795850c5e18d402f807106321b3cb69808707560204166813d038200b2040c771063101c6137827101b61b3c31795852b161a94032850300c201c4411405f84de09c406d86cf0c6a017c3178081023a0244138826f01b61b3c02f958b0102205c0c4862f03990206137827101b61b3c02f95850b36018424481530a060202041c5ef079901ce01c800080b3016403386ce80c7020c0314065a6ae04ba030c3110061015636c804385ba00c2019c24f039d00c60188033018a4212019c03100663d2c06480c3018e455c76e91150a6e010c8ae80550546170403086f1035649aa02ac63101d1010e09d8631022500cea1e80311dba033c8ab818d07e214dc93580ba806300c4073912a8063032c045807301ca456c248803122ae0dbc02a900d1f8603bc095803300860aa4066806480e7022c8ad80e50062455c1b7851900aa40340658fc3008601cc232846b0932454c00080e722561b3c05f80df11bd039e072808b006246bc28c80cb1f86003c07b8190817f032c15480f480e7015480680cb1f8604ac077808b22b6039428c803122ae0dbc00086ad1302129a018c0cb023e039428c8031020603ac8a983770116456c02a900d01963f0c095804301ce10bc1cc80bf08ca125c9a58355229e0c8403986b90036053489580f583fa4bf4a33915e817f039428c80eb22a60a3c07381030116456c02a900d01963f0c095804301ea02fc07f8185272a44ac0fc81fd222a18e48af40eb8062039428c808b22b6015480680cb1f8604ac021836508d6040c07f810101ce03ac8a78105073250b43ca87d700021ab4253410581ce10bc007926a82070ff4045915b01963f0cb2d845308ae45741dd8474806300c47a5808b22b6015480680cb1f860f6407a83eb0fe6454a07fc03302b64eca075c37d020500c6072808b01d6454c0188191098e4144a1e80ff1db9040e0f480cd029a006a018c08b22b60154806851901960fc4080818d280e040c76e837d070a596c01841018196047a075c0eb01c903fe065816f1f8503ae04580ff235e032c7e19565132203aa07fd5ad017d039606580ff08ca040400880d701c90406065820902ca004207fc08b22b6015480680cb1f8603bc07a94e301ea022c8ad8055201a032c7e180ef08a6457425480d72e4d03de2af84c701d503d6045915b01960dbc1b583730292455c8a7915f2b9e0ef41dd845a8117022c07a80cb01ae082207ac08b0a76032c072c10508a1037e14f80f48117022c0658fc301ca41442288a0501be003c09640e58116053c0658185191a0392045c0f720a2032c04540f7a10a032c0b48fc2817f41440658fc3017e114207ad21b21e50196384872900c9032ea7294e10f624214828859702da45746d7908502da45740028055201a456c8ab91af026603fa062c0cb018a3b72075ca0520a102fe6d78a0480ab02fc07b805481cb131c22d40bf80aa062c9c18fc320a2114450280df116d009e05f86610cb60404101932b01ca03d40139556819b44ac0fa815d218901568f2808b10bd00c6098846b229e457c1b380310086033488a8167067613fc3c9878f0f3a03ac45485570ab215fc1ec90f302be01520b3c04322be453c2358131019a445424783670062059c3ce87d5094e5a0c2c3870901960c4c8424167819a44541b3803101d622a42ab85590aee15e41ec90f32766057ea8780c31e9503361b38031019a07ec38a870927661e543ce833b0aee03aa062c0c5287a3d2a0aed12b03de072c879414986ca0dac8a98327229d04ce2328010825b14ec3dc4123887e123428380be822704ec1f7825c81572954b768c02812713642798092813f003c50a4071a3ca1ec40898111091a01c4994406b81563db4144401782ca1502005c0170c16027c035800a802f182c2148016822f01d4320854104e209bc026410f801e296a086c13314b10426138805e813b0274990400b8016060a06dc00b0379027e00584a0811f002c3e9408d8016081a03ac00b13bd019e00588e480bf002c4b5405d8016190a02dc00b12b90166005894e80a3002c49e404f801624da026c00b1255012e00589188093002c48b40358016244a016c00b1215007e005802c8037002c03a40198b6a002e007804900b6016400f81b10036006400583d7098e13a408b809f1045002e00f800b006a0042024c00b003e004444d8049006b3ae4446810d001621ec01a88910036013c27540498016007c00884db10f600d4448805b00b2017402f88ef1139007e02485350a5a006c02c8019003e017c08b833f08de2b1a024c18700b6) (ReplayFast.packedGroup 6 0x4405586990d9e0aa433886d5064a1db442c81d3246e4bdc049407f802202ac34c86a30daa0d3c00480b5017e01fcb4840b586a21232023c85b25ae4e82017c0b104ee012c2b985530159004601792a50162004494d8047012602d405b80a12ba6012a017c047016a00bc064802880230044279803e802300443c180b5016e028c97680b08023011c04980bb080a004400440bb8fca009429180ad0922141405f40258a32009205ac61b016a47dc06340b585f6032a023c0cf005a031a006c3470019002606d803f017629b405a800914fa5be442291a9247e28c2004c0bb01b600fc05a8a6d2df2212c00482f1254a29d402396350a0a29ba05aca6d14ee00240678a7d1462037c42291a924ce286410e8611016a043206fc0db007e02ec26980df017619f45364009948e036c01f80bb14da19f42698a310012039453e91f7065e2862072ca31017629b433e96fd148d037e36f80ba81b702ec51880db108a46a406f8a7709e648fc53e40df81b621148d4884d25ae212c536867d14621b4c06f8a47001209f402f84ef00ea29bc0b2843b0d3e59d206fc0cf14fa499c50c935114b21e7c53940dba7da29b206bc6470b5900460089478819f0044a4e409181222aea065c4f301961c12066d32d2d9e4caa008c0cd0d5213cc00840cd8a32032e3508000810b1b4c9c44025804a0212021c0250085032601280ec818f00940a240c5804a3002061c02509c503060128b28817f009454c40bb804a29ea05bc025145102c60128a40815f009456040ad804a2a2a055c0251589028e0128a548143009455b4093804a2af2047c025160501ce01282dc80df00942764057804a29a2025c025155d00e60128b22803f012c110808f05b20e541cb8281003d00de0128a8d02322b12012c02500e500d626d86e080671b548d493630e3d00360069094804b13d402b84e7004a00d401b803929c2043c03796450a7e00ca037c06f0926013627781948073139c01a84ef021e53940ca85350216124c7b88fdf02e61d3a01bc4e7006a009401c810f0d0e13bc0ca8493006e0e6c3d881ba806f00dcadd804c80af276427385f1071e06a42778d3100ae57cc948832d097a005a03dc07b0122024c5218a8d0ce6176c37188e11095024e2708a8c80f7024403d85f90ce6224a048c001004a2b042798ac30e2621148d484f109de0352031c063147902163f5803e81071a8c2b740258106276401c85f1259e13a432f91cf0002003c02b832d0049020e0418039006a139c00040838072003c5334081801e28e2035c84b10b24d52033c0690d9d016e18780308093077c91189568077016c3d8803b01020184563403b800a00ec0c38000807709c49ab95fb24020e442f7808500760c0cad1808100c2016c024806b04da001404782e48093052cad2403b80b6020413780610076052c024806706fe0e1c2e28091010657ea048c05b00c2020401d94af11ad016e040826f000a018400081870a8218dc21195bb0c62016c048806100760e6c186815301fa132c060409180c2001400080810a82061c21195bb09e6538408888d701f203ec18184cd0ba60b6416e80350a9d020600280d7000101c6002831c806701c401a808100525394087845b05b6598401a810f0122116474181731eea00cc1148f9081233f4c0bd8ee8810357ec03081a3164101c69ea95490be2041a037d19d1fc205ec0b88ef5065a417a012d3470cbe1d2c2f891cf084a0f9c02b8025067d01a603a8017085610a400c405f899e13d45d8802309c5014603a84ef05720adc028805b2a9a005a028c2b900b6045a012c5f100da107c900802500a202b202bd605071e580a028c1f1009b15040004035873200d40cf804d006a067c0288ac680ab11ec2a0803e80a300d40cf94e116410136af480b6806f028c27784bc806b0e6401b82db006a57a41484037809a00e4049805509be20ec01b848f00a21a340078a8302fe2a1a028c00f151100de007804d006e0e649ea84df07ce0d0426c8051033900de026800f09be0f9c26c819d073200dc2a04055807201341cc800f0bda02bc44083e706822c6402684df09b2067429b85ed009a539401c96a3060a0c3c03080af07322204007809307ce0d0493a8641074a519c172809b1cf20a2c756404d81360132028c537074501361cc81f7214100deadd94c1163100b602a80510b2215ccb7691f70072013436b802d155e29045148ab70bc6180c01b83890a1229ea02ac2310072188402a802d0155014630680052d1e014403a93070612001432086cf037254c428780b080ab015c10c805100ea4c1c16f96ed007200fc02a8a41147219ec2f082792e91015602880752dda00fc02b8219260e0b7c01c827d00aa29a4b3b8a6080ab014403a96ed007e086498382df0c1a47dc00285ef2d1e4ba42b9850500a9015e0288075260e0b7c30696ed23ee00e401f8a171452284c510867b0bc209f4ba482130169014602f930705be5bb411891f70072138c0288a41142628bc5168a330da60ecc10c85e72d0a2114b4e85091461014601c96ed00be138c038930705be08c48fb80050c4201a42b9806f063e014436781b900ad01be01c96ed260e0b7c02f84e30552013413e94570f024a743b28851049601ba038c00505720c7c01c823105b901a60348a1b1506292454582190cf6)))) (q (q (ReplayFast.packedGroup 6 0x29c21d8af8806f1434008850d006a1a84382861927fa136c01b8405143100de01a85db0d42143428280150e0a18642e585cd27fa4c1c95284f3006e131c16c866122761b8407081251096288c0428a12806f46643dd95b904661fd201ac6a127fa4c1c2868a24800b521455140038076003c001803f02b6024400b8005006e176c023804910361c2c01a404980062ae402980170bb6098431485751561011e0ad8091002e000c01f8005006e176c1868261008e2134422880b23522f4409a928d0ae62a4c04b86ce808f005c2ed8035007d00de5cb8abf251a215c38593ff150d00160ad8091002e00142ed85e115550016002815b0122005c01f8261006e00d44268845101646a40798bd1247e2b8400485732e9500de00b8aab261628f442684db03921a643a684bb0b724e12002c15b0122000c521801715624c2c4258765109a1d3433d806104c20724901827720d60a540ba822a8007056c03c850d06064a941308003000a033c5138a3f156a1f9c52940038a1a02442868303254a0c3401b85df07f2000c03140378d9e083cbb78272805b003c29a93e08047004405540218046017c35685190c4200b401d80750052059485080d100a2450c0fc813926f20694422873d0e7e46a43bb875d056a099c9338036801713bc010800b008e13c4004804909e20024277800b0042011cb42884523520134279922b15350136b42884b09ba1b4c3488493087659fc143404994fe19cc1cc80c325f613cc5464021808e13c427780bf0012012c00880ab0daa150c94c88570cea21643f787cf0d1a02c4056843b2c8241e414c88288017011c00580570bde108c277971909e202fc198800900960044055929910b64a6c96b86752e8e028430594950ae6586a005c04700160124278800909de13cc54d8021151a10ec01d8449121e182c2b9828d1571012600584f314d5002e278800b0012258442291a925320132005c0090c0a1a3421185ef09de5c6437b885b25364b5c19884e50092181434686f710b21fbc3e1800b009e1384459404f95262314548400b884617bc0059725035a15cc0db8054809319cc53f8a830bc25d1c2a897371509011e05784f309de13c456180d510ae1c2c9858aac805f02ac3038019816e004405580b105ce005c057868d246a21643b2820d0095005e00b808b005e006400b8097007e011c1768072808f004405580bf0d2e0b7c05b8607246a21643e186b3015900be0588017095a02fc056843b002202ac34b86d504ee00ba00cc01101561b540588699003202fc13b80ad087600be20b804a804f09ac05980d28033004405580b1002e1a942588097095e02b403286c3013a4f2417380b7009e016c18d4017802e012c05686cf0ae602c413b8552802f006416f8027002202ac05882e305ce028c05b821d002e001403480b9005e012c1d585ef2976015c0158077015a01bc0618d5e802f006400880ab01620b8c05180cb05ce02dc00b86a505be009c050804703a610fcb454047843a011c98f813f05b20c3c12a95ad0191011e35286610cda1b1c246837b264d00be0029272802f02fc00880ab002e00fc01380a10d2a151436a80b104ee228c056401780320b7c00880ab005e1b3c0438047063a005c107805901620b8c17380a3016e087416c924129c2054a023c0b100ea024c0d780610d9e15cc043801905be009c050801101560b8c17380a3016e087416c95ef03a611043fc804b0fda2772017c019004e028415b82b900b602c405f801101561b5400b808d001211c40564019804e028400880ab0daa02c413b8019009202fa00cc02f01621b3c13b82a9002202ac01380a10bfe1a5400c8115054a1dbc3e84019805e1a94363804b2afe006401380a1002202ac366883906ee15d404980050c8100660588019008d012602e9262808f1b3c017c573002202ac01380a10bfe1a5402580472469006600880ab004e02842ff869505520ae400c8277005e15cc35d86c1270202dc024806710b64a6c2ad83450245019e00880ab004e498c0504049809e15cc00880ab004e02842ff80bf0ed2216c42b929b237e168400480b30091017642c80e30159012606995d1014500be13b82a9002202ac01380a10bfe1a5436a804b0d0600bc05f8049012648dc2ba885b10b24a6c3b793c30ab611b4152404980320ae401380a1002202ac033805d007e109c20e80570012498c3db92c4805f012cabf827700320ae415480270142004405586a5015a00bc049806700ba00fc213841d00ae09a4004402f8d2a48dc2ba885928be20e2013c011015600bc36782a9016202b434c802701460b8c05a843b017e0d4c0048605246a21643b28862804f1a8c01786c7009602b405886cf05720adc330957f03a202ec036834f009201fca428351004e020a024c0b1002202ac16f82e7016e185c10e96070ada04fc16c9309009102ee0588277002202ac34c804b015a1b5405d80bf0876105a05dc02f002202ac1a980090c0a02ea065c0b1002202ac16f82e7019a087405b40bb805e1b3c00c80b105721a8c3638661002202ac05d82df05ce02dc30b821d263e013c12d82d9061e0374064c4c700a902ee351802f0d8e012c0e480b104ee00440558699015a1b3c1548671016a48d442d885925ae1d948dc844d052502d6351802f0d8e012c2a180b104ee) (ReplayFast.packedGroup 5 0x460088017018d004601180b10d32004402b8019002e02bc00f88590fde02b415795b50cee15cc014401f8046499c05b821d0071006601185f901621a6437b80ad10b21d94058824b055e005c0574011804602c434c80110bf21bdc00c885b09e21eac00486f3015900661cc8011007e101c00c85dd004602c434c8155018a0bb4037801e8033058c1cc95e90136005c05880af055e3b4c990805b0081004600b8399009600442db8389001200c400c809b05da01140a08d428023012c2f183990162008c00885c100420b7c17380b7008a00f40e493cd10c1008600885c10096150c01d802301621a648da80b705da03c401e40118022013401780b6801b0084006400b80160032027c071001900a6014800c809b02e4006404981120032023d273001900ee01d800c807b1afc00640398252003201bd585001900d6974800c8067025400640318c1e0032015c5ef0019000e00181be805300ec487400d801a003c543401b80d61b4c019882b108a035a006c00f0019005621d948a801b28f413b800d27da212c3b2975703922aaa001c2f100050036007809280074c1c2828003001a005400d400da60e003428280030037003c54a400d801e1a849fe92a5007223b400185050e0a1864279803f00122a4c50e8a35080a075408d9287220d000e006803509e600c4001826300510036006801b006e00d428286a10e0a18649fe9307254a23b4015849122ee44240ea823d16ba3d641a3951d232100ae00686a127fa4a94476801b006a1c1430c9307007a00ac1a38c62807b003435093fd254a23b401b80350a0a1c1430c85cd260e56e4a8e942301c2046c367866100c22db409f809905c22f4a015d10503aa0992006c505003600d435093fd254a13cc016802b0d860adc0f2803d023614543828619005a4a941ad87050c320484286800d001100f62798505005a00ac35093fd056e4c1c2798ae280570194001831c8037141400d92a5260e00542868ab2803700ac01a85050d421c1430c93fd254a006c01c802911da046c023831d0d8200f409b82370091011e0c693d0807b1b0409b88ed028d006e36786a1254a00dc01a87050c324ff415c82b711da00e4014811b007a006c06c80dd013208dc88491070a4241ca01ec06d001e02f201cc4f3007100ae01a85050d421c1430c93fd254a13cca8e835d284600ac36795f5023600e60018030806f13cc01b403589e600d401bc50d007d00d601a86a127fa4a9401b8047007a15d401c8d2b160d011e0608d2b161100f62028143007a168201bc6a127fa00dc04f80350e0a1864952804715fd012698a916c808f1a6c2a2808f0bb6)) (q (ReplayFast.packedGroup 4 0xfc0a8884f0e2221148d4884d10161ed43d58005043a001c01e8039014a0064004801b0b72004451780130101006e92585031469006694686052456006c1f18a66800f08d401282bd002219fc2ed88ef123a1bf451a865105d21e2c3c487770a0621a4004947d15a210140798373280a149c0fd800710f90016008803f02a221148d4928d0002213440592270e9a009433f86d3000a176c2fc88ef123a0bf4326801f001200640ac822f045a098c2de95d7042a102c03e81c703862c4c40187210e8202a400e401f8022176c0a8884d101624bc0794005802200fc0a8884523524a34000884d0f56001400492692456315400dc03b147600d48f1802b145d00160028011007e054442291a900020064303939d0dee1a3462a804913cd0016008803f02a221148d480012496181c5094001802200fc0a888452352009433f82770d32499c00f891d0dee006c302800900760b7c008803f02a2212c3b2802500460874013804700660004010828102c60b62000c277002200fc0a8884b0f861acc00088c11505000616f82a90002119401d804f000a00b49359369024a00dc90640238022054442587c300321acc50d402180120b7c01d8039008e072c2818277032a049c548809b09fa0724463401f807e0044b7381508033140c50e40178cfe) (q (ReplayFast.packedGroup 2 0x1ec00540038002004400686d3000a005c36e884500062a3454d8a430216138400a8e591b2a53940b24003802e00140088001001a1b7442291a900060044000800d0d322472002c4ef0001000e5708a348003000400180428003000452180110002470c425876504ee2ac40e497571519000602180010022) (ReplayFast.packedGroup 0 0xf000213cc00880010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33733 : (runProg 6 (evenMask 217) (s33733,get4 s33733 0) p33733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h22 h26 h64 h78 h86 h90 h91 h96 h106 h109 h111 h114 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u26 (R u22 (R u14 Z1517 14) 22) 26)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s33733 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3792,(R (R Z7237 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),Z4714,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2033,Z5580,Z2033,Z2033⟩,⟨(R u53 Z2818 53),Z6462,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4096 u15 15),(R Z7447 u30 30),(R u1 Z186 1)⟩,⟨(R u121 Z1280 121),(R (R Z5014 u15 15) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z5737,Z2224,Z2224⟩,⟨(R u57 Z2954 57),Z6744,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4374,(R (R Z7611 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u96 Z1633 96),Z5265,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u111 Z2437 111),(R Z5841 u114 114),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨(R u111 Z3256 111),Z6896,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z732,(R Z4574 u106 106),(R (R Z7802 u64 64) u128 128),Z732⟩,⟨(R u68 Z1860 68),(R (R Z5488 u91 91) u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2677,(R Z6130 u30 30),Z2677,Z2677⟩,⟨Z3593,Z7077,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R (R Z7292 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R Z4931 u15 15) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2068,(R Z5667 u106 106),Z2068,Z2068⟩,⟨Z2859,(R Z6534 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4194 u91 91),(R (R Z7485 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1358,(R Z5038 u15 15),Z1358,Z1358⟩,⟨Z2258,(R (R Z5755 u106 106) u114 114),Z2258,Z2258⟩,⟨(R u121 Z3026 121),Z6784,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z541,Z4413,(R (R Z7677 u64 64) u128 128),Z541⟩,⟨Z1659,Z5297,Z1659,Z1659⟩,⟨Z2472,(R Z5859 u114 114),Z2472,Z2472⟩,⟨Z3382,Z6941,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z771 14),Z4601,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1935,(R Z5505 u91 91),Z1935,Z1935⟩,⟨(R Z2714 u114 114),Z6190,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3647,Z7109,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3866,Z7339,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1152,(R (R Z4964 u15 15) u91 91),Z1152,Z1152⟩,⟨(R u121 Z2125 121),Z5692,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2910 u128 128),Z6646,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z334,Z4246,(R Z7522 u30 30),Z334⟩,⟨(R Z1470 u30 30),(R Z5054 u15 15),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2294 u106 106),(R Z5779 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3093,Z6821,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z577 68),Z4497,(R (R Z7726 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5427 u91 91),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R Z2506 u128 128),Z5974,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3498,(R (R Z6981 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z859,Z4663,Z859,Z859⟩,⟨Z1965,Z5537,Z1965,Z1965⟩,⟨(R u117 Z2737 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3708,(R Z7135 u30 30),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3915 u91 91),(R (R Z7394 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1182,(R (R Z4996 u15 15) u114 114),Z1182,Z1182⟩,⟨Z2161,(R Z5710 u106 106),Z2161,Z2161⟩,⟨(R u121 Z2934 121),Z6718,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4343 u91 91),(R (R Z7577 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1564,Z5230,Z1564,Z1564⟩,⟨(R u14 Z2367 14),(R Z5802 u114 114),(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6851,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z641 109),Z4542,Z7770,(R u109 Z641 109)⟩,⟨(R u4 Z1822 4),(R Z5462 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,Z6058,Z2645,Z2645⟩,⟨Z3563,Z7042,Z3563,Z3563⟩⟩,⟨⟨Z966,(R Z4686 u114 114),Z966,Z966⟩,⟨(R Z1998 u47 47),Z5555,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2758 53),(R Z6362 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3759,(R (R Z7166 u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R Z7248 u30 30),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),Z4726,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2047,Z5586,Z2047,Z2047⟩,⟨(R u53 Z2822 53),Z6471,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4101 u15 15),Z7457,(R u65 Z207 65)⟩,⟨(R u26 Z1296 26),(R (R Z5018 u15 15) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u111 Z2233 111),(R Z5742 u114 114),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u114 114),Z6755,(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩⟩,⟨⟨Z440,(R Z4384 u106 106),(R (R Z7626 u64 64) u128 128),Z440⟩,⟨(R u96 Z1638 96),(R Z5272 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z5845,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3319,Z6902,Z3319,Z3319⟩⟩,⟨⟨Z737,(R Z4578 u106 106),(R (R Z7817 u64 64) u128 128),Z737⟩,⟨(R u53 Z1874 53),(R Z5492 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2683,Z6146,Z2683,Z2683⟩,⟨Z3606,Z7086,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,Z7298,(R u65 Z32 65)⟩,⟨(R u22 Z1088 22),(R Z4935 u15 15),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2073,(R Z5671 u106 106),Z2073,Z2073⟩,⟨(R Z2881 u64 64),(R Z6562 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),Z4210,Z7492,(R Z303 u15 15)⟩,⟨Z1394,(R (R Z5042 u15 15) u114 114),Z1394,Z1394⟩,⟨Z2267,(R Z5760 u106 106),Z2267,Z2267⟩,⟨(R u121 Z3037 121),Z6793,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z546,Z4418,(R Z7688 u30 30),Z546⟩,⟨(R u65 Z1694 65),Z5305,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5865,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3422,Z6953,Z3422,Z3422⟩⟩,⟨⟨(R u96 Z792 96),Z4608,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1943,(R Z5522 u106 106),Z1943,Z1943⟩,⟨(R Z2718 u114 114),Z6226,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3674,Z7114,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3875,(R Z7356 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1160,(R (R Z4969 u15 15) u106 106),Z1160,Z1160⟩,⟨Z2140,(R Z5696 u114 114),Z2140,Z2140⟩,⟨(R u57 Z2917 57),Z6666,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4316 u91 91),Z7533,(R u4 Z341 4)⟩,⟨Z1478,(R Z5210 u91 91),Z1478,Z1478⟩,⟨(R u111 (R u109 Z2334 109) 111),(R Z5783 u106 106),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R Z3100 u128 128),(R (R Z6828 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4504,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1787,(R (R Z5444 u91 91) u106 106),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6002,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3527,(R Z6999 u30 30),Z3527,Z3527⟩⟩,⟨⟨(R u26 (R u22 Z882 22) 26),Z4670,(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨Z1969,Z5541,Z1969,Z1969⟩,⟨(R u117 Z2742 117),Z6306,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3715,Z7141,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4063 u15 15) u91 91),Z7402,(R u68 Z168 68)⟩,⟨(R u96 Z1213 96),(R Z5000 u15 15),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2193,(R Z5716 u106 106),Z2193,Z2193⟩,⟨(R u121 Z2942 121),Z6726,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4350 u91 91),Z7582,(R u68 Z379 68)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5248 u106 106),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u109 Z2382 109),Z5807,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3204,(R (R Z6862 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u14 Z653 14),Z4552,Z7777,(R u14 Z653 14)⟩,⟨(R u4 Z1831 4),(R (R (R Z5467 u91 91) u106 106) u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,Z6094,Z2659,Z2659⟩,⟨Z3569,Z7057,Z3569,Z3569⟩⟩,⟨⟨Z970,(R Z4692 u114 114),Z970,Z970⟩,⟨Z2007,(R Z5566 u114 114),Z2007,Z2007⟩,⟨(R u53 (R u22 Z2762 22) 53),(R (R Z6398 u64 64) u128 128),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,⟨Z3763,Z7179,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R (R Z7264 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),Z4732,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2055,(R Z5657 u114 114),Z2055,Z2055⟩,⟨(R u117 Z2836 117),(R Z6494 u30 30),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4108 u15 15),Z7468,(R u65 Z214 65)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5023 u15 15) u114 114),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2243,Z5746,Z2243,Z2243⟩,⟨(R u57 Z3002 57),(R Z6769 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4397 u114 114),(R (R Z7642 u64 64) u128 128),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u96 Z1646 96),Z5278,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u111 Z2445 111),Z5849,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3337,Z6919,Z3337,Z3337⟩⟩,⟨⟨Z743,(R Z4582 u106 106),(R (R Z7826 u64 64) u128 128),Z743⟩,⟨(R u117 Z1907 117),(R (R Z5496 u91 91) u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2697,Z6154,Z2697,Z2697⟩,⟨Z3620,(R (R Z7094 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3841,Z7307,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R u22 Z1101 22) u30 30),(R (R Z4955 u15 15) u91 91),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2079,Z5676,Z2079,Z2079⟩,⟨Z2895,Z6594,Z2895,Z2895⟩⟩,⟨⟨Z315,(R Z4229 u114 114),(R (R Z7500 u64 64) u128 128),Z315⟩,⟨(R u26 Z1409 26),(R (R Z5046 u15 15) u114 114),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2278,(R Z5771 u106 106),Z2278,Z2278⟩,⟨(R Z3073 u64 64),Z6800,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4474 u106 106),Z7700,(R u4 Z555 4)⟩,⟨Z1712,Z5312,Z1712,Z1712⟩,⟨(R u111 Z2484 111),Z5870,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3430,Z6962,Z3430,Z3430⟩⟩,⟨⟨(R Z806 u78 78),Z4614,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1949,Z5527,Z1949,Z1949⟩,⟨(R u53 Z2724 53),Z6246,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3682,Z7123,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,(R (R (R Z7361 u30 30) u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1166,(R Z4975 u15 15),Z1166,Z1166⟩,⟨Z2148,Z5700,Z2148,Z2148⟩,⟨(R u57 Z2922 57),Z6682,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4329 u91 91) u106 106),(R (R Z7545 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R Z1495 u125 125),(R Z5219 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2359,(R Z5787 u106 106),Z2359,Z2359⟩,⟨(R Z3104 u128 128),Z6835,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4520,(R Z7750 u30 30),(R u68 Z592 68)⟩,⟨Z1799,(R Z5449 u91 91),Z1799,Z1799⟩,⟨Z2581,Z6022,Z2581,Z2581⟩,⟨Z3534,(R (R Z7008 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z4676 u114 114),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1973,(R Z5546 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2748 117),Z6326,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3721,Z7150,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4076 u15 15),Z7418,(R u68 Z172 68)⟩,⟨(R u96 Z1228 96),(R Z5005 u15 15),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2212 u47 47),Z5721,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2946,Z6734,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z392 1),(R Z4361 u91 91),(R Z7588 u30 30),(R u1 Z392 1)⟩,⟨(R u96 Z1583 96),Z5253,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z5812,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z6873 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4564 u106 106),Z7785,(R u14 Z659 14)⟩,⟨(R u4 Z1837 4),(R (R Z5472 u91 91) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,Z6109,Z2665,Z2665⟩,⟨Z3577,Z7063,Z3577,Z3577⟩⟩,⟨⟨(R u4 Z980 4),Z4698,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u111 Z2012 111),Z5570,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2787 117),Z6418,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3780,Z7193,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,Z7279,(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z4926 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2064,Z5662,Z2064,Z2064⟩,⟨(R u117 Z2846 117),Z6506,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4114 u15 15),Z7475,(R u14 Z243 14)⟩,⟨Z1344,(R Z5027 u15 15),Z1344,Z1344⟩,⟨Z2248,Z5750,Z2248,Z2248⟩,⟨(R u57 Z3012 57),(R (R Z6778 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4406,(R (R Z7659 u64 64) u128 128),(R Z515 u15 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5292 u114 114),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2454,(R Z5853 u114 114),Z2454,Z2454⟩,⟨Z3353,(R (R Z6931 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u111 Z749 111),(R Z4588 u106 106),(R (R Z7839 u64 64) u128 128),(R u111 Z749 111)⟩,⟨Z1924,(R Z5500 u91 91),Z1924,Z1924⟩,⟨Z2701,Z6174,Z2701,Z2701⟩,⟨Z3639,Z7103,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3860,Z7327,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R (R (R Z4960 u15 15) u91 91) u114 114),Z1135,Z1135⟩,⟨Z2083,(R Z5687 u114 114),Z2083,Z2083⟩,⟨Z2904,(R (R Z6626 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z329,Z4235,(R (R Z7511 u64 64) u128 128),Z329⟩,⟨(R u96 Z1439 96),(R Z5050 u15 15),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2290 u106 106),(R (R Z5775 u106 106) u114 114),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3086,Z6812,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z563 4),(R Z4492 u114 114),Z7707,(R u4 Z563 4)⟩,⟨Z1735,(R Z5422 u91 91),Z1735,Z1735⟩,⟨Z2491,Z5958,Z2491,Z2491⟩,⟨Z3456,Z6976,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z845 65),Z4653,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,(R Z5532 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2729 53),Z6270,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3691,(R Z7129 u30 30),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,Z7384,(R u68 Z160 68)⟩,⟨Z1178,(R Z4991 u15 15),Z1178,Z1178⟩,⟨Z2154,Z5705,Z2154,Z2154⟩,⟨(R u57 Z2929 57),(R (R Z6697 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4334 u91 91),(R (R Z7563 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R Z1499 u125 125),(R Z5225 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u14 Z2363 14),Z5798,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3158,(R Z6844 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z607 14),(R Z4530 u114 114),(R Z7759 u30 30),(R u14 Z607 14)⟩,⟨Z1815,(R Z5455 u91 91),Z1815,Z1815⟩,⟨Z2623,Z6042,Z2623,Z2623⟩,⟨Z3545,(R (R Z7030 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z940,(R Z4681 u114 114),Z940,Z940⟩,⟨Z1977,(R Z5550 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2754 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3727,Z7158,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4084 u15 15) u106 106),Z7430,(R u1 Z176 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5009 u15 15),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2217,(R Z5732 u114 114),Z2217,Z2217⟩,⟨(R u57 (R u26 Z2950 26) 57),Z6739,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4366 u91 91),Z7600,(R u65 Z421 65)⟩,⟨Z1593,(R Z5258 u106 106),Z1593,Z1593⟩,⟨(R u111 Z2433 111),Z5816,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R Z3233 u64 64),(R (R Z6883 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4568 u106 106) u114 114),(R (R Z7793 u64 64) u128 128),(R u14 Z667 14)⟩,⟨(R u68 Z1853 68),(R Z5477 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2670,Z6121,Z2670,Z2670⟩,⟨Z3585,Z7071,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z987 4),Z4705,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u111 Z2023 111),(R Z5576 u114 114),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2808 53),Z6442,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3786,(R Z7205 u30 30),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R Z7238 u30 30),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),Z4717,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2036,Z5582,Z2036,Z2036⟩,⟨(R u53 Z2819 53),Z6466,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z188 1),(R (R Z4097 u15 15) u114 114),(R Z7449 u30 30),(R u1 Z188 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5015 u15 15) u106 106) u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u111 Z2226 111),(R Z5738 u114 114),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 (R u26 Z2955 26) 57),(R (R Z6747 u64 64) u128 128),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4378,Z7613,(R u65 Z430 65)⟩,⟨(R u96 Z1634 96),Z5266,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u111 (R u109 Z2438 109) 111),(R Z5842 u114 114),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨(R u111 Z3257 111),Z6897,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z733,(R Z4575 u106 106),Z7804,Z733⟩,⟨(R u68 Z1862 68),(R Z5489 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2678,(R Z6131 u30 30),Z2678,Z2678⟩,⟨Z3594,(R (R Z7081 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,Z7295,(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R Z4932 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2070,(R Z5668 u106 106),Z2070,Z2070⟩,⟨Z2865,(R Z6542 u30 30),Z2865,Z2865⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4197,(R (R Z7488 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨Z1363,(R Z5039 u15 15),Z1363,Z1363⟩,⟨Z2259,(R Z5757 u106 106),Z2259,Z2259⟩,⟨(R u121 Z3027 121),Z6787,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4414,(R (R Z7681 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R u1 Z1663 1),(R Z5301 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5861 u114 114),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3385,(R (R Z6945 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z773 14),Z4602,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1937,(R Z5507 u91 91),Z1937,Z1937⟩,⟨(R Z2715 u114 114),(R Z6194 u30 30),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3651,Z7111,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3868,(R (R Z7342 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1155,(R (R Z4965 u15 15) u91 91),Z1155,Z1155⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5693 u114 114),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2911 u128 128),(R (R Z6650 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z4250,(R Z7525 u30 30),(R u4 Z335 4)⟩,⟨(R Z1472 u30 30),(R Z5055 u15 15),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 (R u109 Z2322 109) 111),(R Z5780 u106 106),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨Z3094,Z6823,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z580 68),Z4498,(R (R Z7729 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5428 u91 91),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5978,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3501,Z6990,Z3501,Z3501⟩⟩,⟨⟨(R u26 (R u22 Z869 22) 26),Z4665,(R u26 (R u22 Z869 22) 26),(R u26 (R u22 Z869 22) 26)⟩,⟨Z1966,Z5538,Z1966,Z1966⟩,⟨(R u117 Z2738 117),Z6294,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3710,(R (R (R Z7136 u30 30) u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4054 u15 15),(R (R Z7397 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u22 Z1186 22),(R Z4997 u15 15),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2162,(R Z5713 u106 106),Z2162,Z2162⟩,⟨(R u121 Z2936 121),Z6719,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4344 u91 91),(R Z7578 u30 30),(R u68 Z373 68)⟩,⟨Z1566,Z5231,Z1566,Z1566⟩,⟨(R u14 Z2368 14),(R Z5803 u114 114),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3183 u30 30),Z6852,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u109 Z644 109),Z4546,Z7771,(R u109 Z644 109)⟩,⟨(R u4 Z1825 4),(R Z5463 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,(R Z6062 u30 30),Z2646,Z2646⟩,⟨Z3564,Z7048,Z3564,Z3564⟩⟩,⟨⟨(R Z967 u91 91),(R Z4688 u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2001 u47 47),Z5556,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2759 53),Z6366,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3760,(R (R Z7169 u64 64) u128 128),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R Z7253 u30 30),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),Z4728,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2050,(R Z5653 u106 106),Z2050,Z2050⟩,⟨(R u117 Z2833 117),Z6474,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4102 u15 15),Z7459,(R u65 Z208 65)⟩,⟨(R u26 Z1302 26),(R (R Z5019 u15 15) u106 106),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u111 Z2234 111),Z5743,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z2999,(R (R Z6763 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4386,(R (R Z7629 u64 64) u128 128),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u96 Z1640 96),(R Z5273 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u111 (R u109 Z2442 109) 111),Z5846,(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,⟨Z3331,Z6904,Z3331,Z3331⟩⟩,⟨⟨(R u111 Z738 111),(R Z4579 u106 106),Z7819,(R u111 Z738 111)⟩,⟨(R u117 Z1900 117),(R Z5493 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2689,Z6149,Z2689,Z2689⟩,⟨Z3609,Z7087,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,Z7301,(R u65 Z33 65)⟩,⟨(R (R u22 Z1097 22) u30 30),(R Z4936 u15 15),(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2076,Z5673,Z2076,Z2076⟩,⟨(R Z2883 u64 64),(R (R (R Z6565 u30 30) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z304,(R Z4214 u106 106),Z7493,Z304⟩,⟨(R u26 Z1396 26),(R (R Z5043 u15 15) u114 114),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2268,(R (R Z5768 u106 106) u114 114),Z2268,Z2268⟩,⟨(R u121 Z3039 121),(R Z6796 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4470,(R (R (R Z7696 u30 30) u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u65 Z1698 65),Z5306,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2480 u64 64),Z5867,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3425,Z6954,Z3425,Z3425⟩⟩,⟨⟨(R u96 Z794 96),Z4610,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1945,Z5523,Z1945,Z1945⟩,⟨(R u53 Z2721 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3675,(R (R Z7117 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3876,(R Z7357 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1161,(R Z4972 u15 15),Z1161,Z1161⟩,⟨Z2141,(R Z5697 u114 114),Z2141,Z2141⟩,⟨(R u57 Z2918 57),(R (R Z6669 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4322 u91 91),Z7537,(R u4 Z345 4)⟩,⟨Z1479,(R (R Z5212 u91 91) u106 106),Z1479,Z1479⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z5784 u106 106),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R Z3101 u128 128),(R Z6829 u30 30),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4506,(R Z7743 u30 30),(R u68 Z587 68)⟩,⟨Z1788,(R Z5445 u91 91),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6006,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3530,(R (R (R Z7000 u30 30) u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z4672,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1970,(R Z5542 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2744 117),(R Z6310 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3716,Z7143,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4064 u15 15) u91 91),(R (R Z7410 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u96 Z1216 96),(R Z5001 u15 15),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2198,Z5718,Z2198,Z2198⟩,⟨(R u121 Z2943 121),Z6727,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z384,(R Z4352 u91 91),Z7583,Z384⟩,⟨(R (R Z1578 u15 15) u32 32),Z5249,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2388,Z5809,Z2388,Z2388⟩,⟨(R (R Z3205 u125 125) u128 128),Z6867,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4554 u106 106),Z7778,(R u14 Z654 14)⟩,⟨(R u4 Z1833 4),(R (R Z5468 u91 91) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,(R (R Z6098 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3570,(R Z7058 u30 30),Z3570,Z3570⟩⟩,⟨⟨(R u4 Z973 4),Z4693,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u111 Z2008 111),Z5567,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 (R u22 Z2763 22) 53),Z6402,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,⟨Z3775,(R (R Z7187 u64 64) u128 128),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,(R (R Z7271 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z4922 u15 15) u91 91),Z1023,Z1023⟩,⟨Z2056,Z5659,Z2056,Z2056⟩,⟨(R u117 Z2843 117),Z6498,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4110 u15 15),Z7469,(R u65 Z218 65)⟩,⟨(R u26 Z1312 26),(R Z5024 u15 15),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2245,Z5747,Z2245,Z2245⟩,⟨(R u57 Z3003 57),Z6773,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4398 u114 114),(R Z7643 u30 30),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u96 Z1649 96),Z5281,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u111 Z2446 111),Z5850,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3341,Z6923,Z3341,Z3341⟩⟩,⟨⟨(R u111 Z744 111),(R Z4583 u106 106),(R (R Z7829 u64 64) u128 128),(R u111 Z744 111)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5497 u91 91) u114 114),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2698,Z6162,Z2698,Z2698⟩,⟨Z3632,Z7095,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3854,(R Z7310 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R u22 Z1102 22) u30 30),(R (R (R Z4956 u15 15) u91 91) u106 106),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2080,Z5677,Z2080,Z2080⟩,⟨Z2897,(R (R Z6597 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z317,(R Z4230 u114 114),(R Z7502 u30 30),Z317⟩,⟨(R u26 Z1410 26),(R Z5047 u15 15),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2285,(R Z5772 u106 106),Z2285,Z2285⟩,⟨(R Z3074 u64 64),(R (R Z6805 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4480,Z7703,(R u4 Z557 4)⟩,⟨Z1726,(R Z5419 u91 91),Z1726,Z1726⟩,⟨(R u111 Z2485 111),Z5871,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3441,Z6967,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),Z4617,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1950,Z5528,Z1950,Z1950⟩,⟨(R u53 Z2725 53),Z6250,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3683,Z7124,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3880,Z7365,(R u4 Z154 4)⟩,⟨Z1172,(R Z4976 u15 15),Z1172,Z1172⟩,⟨Z2149,Z5701,Z2149,Z2149⟩,⟨(R u57 Z2926 57),(R (R Z6685 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4330 u91 91) u106 106),(R (R Z7551 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R Z1496 u125 125),(R Z5221 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2360,(R Z5788 u106 106),Z2360,Z2360⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6838 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z595,Z4526,(R (R (R Z7753 u30 30) u64 64) u128 128),Z595⟩,⟨Z1808,(R Z5450 u91 91),Z1808,Z1808⟩,⟨Z2582,(R (R Z6026 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3536,(R (R Z7015 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z917,(R Z4678 u114 114),Z917,Z917⟩,⟨Z1974,(R Z5547 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2751 117),Z6330,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3722,(R (R Z7151 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4077 u15 15),(R (R Z7422 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R Z1231 u86 86),(R (R Z5006 u15 15) u114 114),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2213,Z5722,Z2213,Z2213⟩,⟨(R u57 Z2947 57),Z6735,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4362 u91 91),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u96 Z1587 96),Z5254,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z5813,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R Z3209 u125 125),Z6874,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4565 u106 106) u114 114),(R (R Z7786 u64 64) u128 128),(R u14 Z661 14)⟩,⟨(R u4 Z1838 4),(R Z5474 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,Z6110,Z2666,Z2666⟩,⟨Z3579,Z7064,Z3579,Z3579⟩⟩,⟨⟨(R u4 Z982 4),Z4700,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u111 Z2018 111),Z5571,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R (R Z2805 u86 86) u114 114),Z6422,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,⟨Z3782,Z7197,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R (R Z7282 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R (R Z4927 u15 15) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2065,(R Z5663 u106 106),Z2065,Z2065⟩,⟨(R u117 Z2847 117),Z6514,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u22 (R u14 Z248 14) 22),(R Z4116 u15 15),(R (R Z7478 u64 64) u128 128),(R u22 (R u14 Z248 14) 22)⟩,⟨Z1346,(R Z5028 u15 15),Z1346,Z1346⟩,⟨Z2253,Z5751,Z2253,Z2253⟩,⟨(R u57 Z3013 57),Z6781,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4409,Z7661,(R Z518 u15 15)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5294,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2465,(R Z5854 u114 114),Z2465,Z2465⟩,⟨Z3355,Z6933,Z3355,Z3355⟩⟩,⟨⟨(R u111 Z750 111),Z4596,(R (R Z7842 u64 64) u128 128),(R u111 Z750 111)⟩,⟨Z1929,(R Z5501 u91 91),Z1929,Z1929⟩,⟨Z2709,Z6178,Z2709,Z2709⟩,⟨Z3641,Z7105,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3861,(R (R Z7331 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,(R (R Z4961 u15 15) u91 91),Z1137,Z1137⟩,⟨(R u57 Z2086 57),Z5688,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2906 u128 128),Z6630,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z330,Z4238,(R Z7512 u30 30),Z330⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5051 u15 15),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R Z2291 u106 106),(R (R Z5776 u106 106) u114 114),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3087,Z6813,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z564 4),Z4493,Z7708,(R u4 Z564 4)⟩,⟨Z1736,(R Z5424 u91 91),Z1736,Z1736⟩,⟨Z2493,Z5962,Z2493,Z2493⟩,⟨Z3469,Z6977,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z849 65),Z4656,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1961,Z5533,Z1961,Z1961⟩,⟨(R u53 Z2732 53),Z6274,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3692,(R Z7131 u30 30),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R (R Z7387 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1179,(R (R Z4992 u15 15) u106 106),Z1179,Z1179⟩,⟨Z2157,Z5706,Z2157,Z2157⟩,⟨(R u121 Z2930 121),(R (R Z6698 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4335 u91 91),(R (R Z7566 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u96 Z1530 96),Z5226,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u14 Z2364 14),Z5799,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3179 u64 64),(R Z6846 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4533,(R (R (R Z7762 u30 30) u64 64) u128 128),(R (R Z625 u15 15) u45 45)⟩,⟨Z1816,(R Z5457 u91 91),Z1816,Z1816⟩,⟨Z2634,Z6046,Z2634,Z2634⟩,⟨Z3547,(R (R Z7033 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z941,(R Z4682 u114 114),Z941,Z941⟩,⟨Z1983,Z5552,Z1983,Z1983⟩,⟨(R u53 Z2755 53),Z6350,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3729,Z7159,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4088 u15 15),(R (R Z7433 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5010 u15 15),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u111 Z2220 111),Z5734,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2951 57),Z6740,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4367 u91 91),Z7601,(R u65 Z422 65)⟩,⟨Z1594,Z5259,Z1594,Z1594⟩,⟨(R u111 Z2434 111),(R Z5838 u114 114),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6888,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4569 u106 106),(R (R Z7796 u64 64) u128 128),(R u14 Z670 14)⟩,⟨(R u68 Z1854 68),(R Z5478 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,Z6122,Z2671,Z2671⟩,⟨Z3586,(R Z7072 u30 30),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z989 4),Z4706,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2026,Z5577,Z2026,Z2026⟩,⟨(R u53 Z2809 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3787,(R Z7217 u30 30),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3795,Z7242,(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),Z4718,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2038,Z5583,Z2038,Z2038⟩,⟨(R u53 Z2820 53),Z6469,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4098 u15 15) u114 114),(R (R (R Z7452 u30 30) u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u26 Z1290 26),(R (R Z5016 u15 15) u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u111 Z2228 111),(R Z5740 u114 114),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 (R u26 Z2956 26) 57),Z6750,(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4381 u106 106),(R (R Z7617 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u96 Z1635 96),(R Z5270 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z5843,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6899,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u111 Z735 111),(R Z4576 u106 106),(R (R Z7807 u64 64) u128 128),(R u111 Z735 111)⟩,⟨(R u68 Z1863 68),(R Z5490 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2680,Z6133,Z2680,Z2680⟩,⟨Z3595,Z7082,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,Z7296,(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R Z4933 u15 15),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2071,(R Z5669 u106 106),Z2071,Z2071⟩,⟨Z2878,(R Z6553 u30 30),Z2878,Z2878⟩⟩,⟨⟨Z281,Z4198,Z7490,Z281⟩,⟨Z1364,(R Z5040 u15 15),Z1364,Z1364⟩,⟨Z2264,(R Z5758 u106 106),Z2264,Z2264⟩,⟨(R u121 Z3028 121),Z6788,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4416,(R (R Z7684 u64 64) u128 128),(R Z544 u91 91)⟩,⟨(R u1 Z1666 1),(R Z5302 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z5862 u114 114),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3386,Z6946,Z3386,Z3386⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4604,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1939,(R Z5508 u91 91),Z1939,Z1939⟩,⟨(R Z2716 u114 114),Z6210,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3671,Z7112,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3873,Z7349,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1156,(R Z4967 u15 15),Z1156,Z1156⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5694 u114 114),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2914 57),Z6654,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4252,(R (R (R Z7530 u30 30) u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1474,(R Z5056 u15 15),Z1474,Z1474⟩,⟨(R u111 (R u109 Z2323 109) 111),(R Z5781 u106 106),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3098,Z6824,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z581 68),Z4501,(R (R Z7732 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1765,(R Z5430 u91 91),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5986,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3503,(R (R Z6991 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R u26 Z873 26),Z4666,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1967,Z5539,Z1967,Z1967⟩,⟨(R u117 Z2740 117),Z6298,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3712,Z7137,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4056 u15 15),Z7398,(R u68 Z166 68)⟩,⟨(R u22 Z1195 22),(R Z4998 u15 15),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2189,(R Z5714 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2937 121),Z6722,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4346 u91 91) u114 114),Z7579,(R u68 Z377 68)⟩,⟨Z1568,Z5232,Z1568,Z1568⟩,⟨(R u109 Z2376 109),(R Z5805 u114 114),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R Z3184 u30 30) u64 64),Z6854,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z645 109),Z4548,Z7772,(R u109 Z645 109)⟩,⟨(R u4 Z1827 4),(R (R Z5464 u91 91) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z6074,Z2649,Z2649⟩,⟨Z3566,(R (R Z7052 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R Z968 u91 91),(R Z4689 u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2002 u47 47),Z5557,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 (R u22 Z2760 22) 53),Z6374,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,⟨Z3761,(R (R Z7172 u64 64) u128 128),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R (R (R Z7256 u30 30) u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),Z4729,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2052,Z5654,Z2052,Z2052⟩,⟨(R u117 Z2834 117),Z6486,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4104 u15 15),(R (R Z7460 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u26 Z1308 26),(R (R Z5020 u15 15) u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2239,Z5744,Z2239,Z2239⟩,⟨(R u57 Z3000 57),Z6764,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4394,(R (R Z7632 u64 64) u128 128),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1643 96),(R Z5275 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u111 (R u109 Z2443 109) 111),Z5847,(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,⟨Z3333,Z6910,Z3333,Z3333⟩⟩,⟨⟨(R u111 Z740 111),(R Z4580 u106 106),Z7821,(R u111 Z740 111)⟩,⟨(R u117 Z1903 117),(R (R Z5494 u91 91) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2690,Z6150,Z2690,Z2690⟩,⟨Z3611,Z7090,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,Z7302,(R u65 Z34 65)⟩,⟨(R (R u22 Z1098 22) u30 30),(R (R Z4952 u15 15) u91 91),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2077,(R Z5674 u114 114),Z2077,Z2077⟩,⟨Z2891,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R Z306 u15 15),(R Z4216 u106 106),Z7494,(R Z306 u15 15)⟩,⟨(R u26 Z1397 26),(R (R Z5044 u15 15) u114 114),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2274,(R Z5769 u106 106),Z2274,Z2274⟩,⟨Z3052,Z6797,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z551 4),Z4472,Z7697,(R u4 Z551 4)⟩,⟨(R u65 Z1700 65),Z5309,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2481 111),Z5868,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3427,Z6957,Z3427,Z3427⟩⟩,⟨⟨(R u96 Z803 96),Z4611,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1946,Z5525,Z1946,Z1946⟩,⟨(R u53 Z2722 53),Z6234,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3677,(R Z7118 u30 30),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3877,(R Z7358 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1162,(R (R Z4973 u15 15) u114 114),Z1162,Z1162⟩,⟨Z2145,Z5698,Z2145,Z2145⟩,⟨(R u57 Z2920 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4326 u91 91),(R (R Z7538 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1481,(R Z5215 u91 91),Z1481,Z1481⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5785 u106 106),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3102,Z6831,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z589 68),Z4510,(R Z7744 u30 30),(R u68 Z589 68)⟩,⟨Z1789,(R Z5447 u91 91),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6010,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,Z7005,Z3531,Z3531⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z4673 u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1971,(R Z5544 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2745 117),Z6318,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3718,(R (R Z7144 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4066 u15 15),Z7412,(R u68 Z170 68)⟩,⟨(R u96 Z1217 96),(R (R Z5002 u15 15) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2204,(R Z5719 u114 114),Z2204,Z2204⟩,⟨(R u121 Z2944 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,(R Z4354 u91 91),Z7586,Z387⟩,⟨(R u96 Z1581 96),Z5251,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5810,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z6868 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4556 u106 106),(R (R Z7781 u64 64) u128 128),(R u14 Z656 14)⟩,⟨(R u4 Z1834 4),(R (R Z5469 u91 91) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,Z6101,Z2661,Z2661⟩,⟨Z3574,Z7059,Z3574,Z3574⟩⟩,⟨⟨(R u4 Z976 4),Z4694,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2010,Z5568,Z2010,Z2010⟩,⟨(R u117 Z2781 117),Z6406,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3776,Z7189,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3809,Z7273,(R u65 Z22 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z4923 u15 15),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z2059,Z5660,Z2059,Z2059⟩,⟨(R u117 Z2844 117),Z6501,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4112 u15 15),(R (R Z7473 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R (R u26 Z1313 26) u30 30),(R Z5025 u15 15),(R (R u26 Z1313 26) u30 30),(R (R u26 Z1313 26) u30 30)⟩,⟨Z2246,Z5748,Z2246,Z2246⟩,⟨(R u57 Z3010 57),Z6774,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,(R Z4399 u114 114),(R (R (R Z7651 u30 30) u64 64) u128 128),Z493⟩,⟨(R u96 Z1653 96),Z5283,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u111 Z2447 111),Z5851,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3351,Z6927,Z3351,Z3351⟩⟩,⟨⟨(R u111 Z746 111),(R Z4584 u106 106),Z7833,(R u111 Z746 111)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5498 u91 91) u114 114),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2699,(R (R Z6165 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3633,Z7098,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3858,(R (R Z7319 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,(R (R Z4957 u15 15) u91 91),Z1129,Z1129⟩,⟨Z2081,Z5678,Z2081,Z2081⟩,⟨Z2898,(R (R Z6598 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z327,Z4233,Z7503,Z327⟩,⟨(R Z1419 u32 32),(R Z5048 u15 15),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2287,(R Z5773 u106 106),Z2287,Z2287⟩,⟨(R Z3075 u64 64),(R Z6808 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4489 u114 114),(R (R Z7704 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1729,(R Z5420 u91 91),Z1729,Z1729⟩,⟨(R u111 Z2487 111),Z5872,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3443,Z6969,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z840 65),Z4619,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z5529,Z1954,Z1954⟩,⟨(R u53 Z2726 53),(R Z6254 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3684,(R (R Z7127 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,Z7366,(R u4 Z158 4)⟩,⟨Z1176,(R Z4977 u15 15),Z1176,Z1176⟩,⟨Z2150,Z5702,Z2150,Z2150⟩,⟨(R u57 Z2927 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4331 u91 91) u106 106),(R (R Z7556 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R Z1497 u125 125),Z5223,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u14 Z2361 14),(R Z5796 u114 114),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6839 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z599,Z4528,(R Z7755 u30 30),Z599⟩,⟨Z1813,(R Z5453 u91 91),Z1813,Z1813⟩,⟨Z2585,Z6030,Z2585,Z2585⟩,⟨Z3538,(R (R Z7021 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z935,(R Z4679 u114 114),Z935,Z935⟩,⟨Z1975,(R Z5548 u106 106),Z1975,Z1975⟩,⟨(R (R u117 Z2752 117) u125 125),Z6334,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3725,Z7156,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4080 u15 15),Z7428,(R u68 Z174 68)⟩,⟨Z1235,(R Z5007 u15 15),Z1235,Z1235⟩,⟨(R Z2215 u47 47),Z5723,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2948 57),Z6737,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4364 u91 91),Z7597,(R u65 Z415 65)⟩,⟨(R u96 Z1588 96),Z5256,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 (R u109 Z2431 109) 111),Z5814,(R u111 (R u109 Z2431 109) 111),(R u111 (R u109 Z2431 109) 111)⟩,⟨Z3211,(R (R Z6877 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4566 u106 106) u114 114),Z7787,(R u14 Z663 14)⟩,⟨(R u68 Z1848 68),(R (R Z5475 u91 91) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,Z6118,Z2667,Z2667⟩,⟨Z3581,(R (R Z7067 u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨(R u4 Z984 4),Z4701,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u111 Z2020 111),(R Z5572 u114 114),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2806,Z6430,Z2806,Z2806⟩,⟨Z3783,(R (R Z7201 u64 64) u128 128),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R (R Z7286 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R Z4928 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2066,(R Z5665 u106 106),Z2066,Z2066⟩,⟨(R u117 Z2848 117),Z6526,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4118 u15 15),Z7479,(R (R Z275 u78 78) u86 86)⟩,⟨Z1347,(R (R Z5036 u15 15) u114 114),Z1347,Z1347⟩,⟨Z2254,Z5752,Z2254,Z2254⟩,⟨(R u57 Z3014 57),Z6782,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z523,Z4410,(R (R Z7666 u64 64) u128 128),Z523⟩,⟨(R (R u96 Z1657 96) u128 128),Z5295,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2467,(R Z5855 u114 114),Z2467,Z2467⟩,⟨Z3357,Z6934,Z3357,Z3357⟩⟩,⟨⟨Z752,(R Z4599 u114 114),(R (R Z7845 u64 64) u128 128),Z752⟩,⟨Z1931,(R Z5502 u91 91),Z1931,Z1931⟩,⟨Z2710,Z6182,Z2710,Z2710⟩,⟨Z3642,(R (R Z7106 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3863,Z7334,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1146,(R (R Z4962 u15 15) u91 91),Z1146,Z1146⟩,⟨(R u57 Z2097 57),Z5689,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2907 u128 128),Z6634,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z332,Z4242,Z7513,Z332⟩,⟨Z1447,(R Z5052 u15 15),Z1447,Z1447⟩,⟨(R Z2292 u106 106),(R (R Z5777 u106 106) u114 114),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3088,(R (R Z6817 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z566 4),Z4494,(R (R Z7722 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R Z1760 u106 106),(R (R Z5425 u91 91) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2495,Z5966,Z2495,Z2495⟩,⟨Z3471,Z6978,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),Z4658,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,Z5535,Z1963,Z1963⟩,⟨(R u53 Z2735 53),Z6278,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3696,(R Z7132 u30 30),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,Z7388,(R u68 Z162 68)⟩,⟨Z1180,(R Z4993 u15 15),Z1180,Z1180⟩,⟨Z2158,Z5707,Z2158,Z2158⟩,⟨(R u121 Z2932 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4341 u91 91),Z7569,(R u68 Z367 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5228,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2365,Z5800,Z2365,Z2365⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z6847 u30 30) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z637,Z4538,(R (R (R Z7765 u30 30) u64 64) u128 128),Z637⟩,⟨Z1817,(R Z5460 u91 91),Z1817,Z1817⟩,⟨Z2635,Z6050,Z2635,Z2635⟩,⟨Z3548,(R (R Z7036 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨Z956,(R Z4683 u114 114),Z956,Z956⟩,⟨Z1984,(R Z5553 u114 114),Z1984,Z1984⟩,⟨(R u53 Z2756 53),Z6354,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3756,(R (R Z7162 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4093 u15 15),Z7439,(R u1 Z181 1)⟩,⟨(R u57 Z1248 57),(R Z5011 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2221 111),Z5735,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2952 57),Z6742,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4368 u91 91),Z7603,(R u65 Z424 65)⟩,⟨Z1599,Z5261,Z1599,Z1599⟩,⟨(R u111 Z2435 111),(R Z5839 u114 114),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6889,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4570 u106 106),Z7797,(R (R u14 Z677 14) u30 30)⟩,⟨(R u68 Z1857 68),(R Z5479 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2672,Z6126,Z2672,Z2672⟩,⟨Z3589,Z7073,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z990 4),Z4708,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,Z5578,Z2030,Z2030⟩,⟨(R u53 Z2810 53),Z6450,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3789,Z7221,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3797,(R (R Z7247 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),Z4722,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2044,Z5585,Z2044,Z2044⟩,⟨(R u53 Z2821 53),Z6470,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4100 u15 15) u114 114),Z7453,(R u65 Z206 65)⟩,⟨(R u26 Z1291 26),(R (R Z5017 u15 15) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u111 Z2232 111),(R Z5741 u114 114),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2973 121),Z6751,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z436,(R Z4382 u106 106),(R (R Z7622 u64 64) u128 128),Z436⟩,⟨(R u96 Z1637 96),(R (R Z5271 u106 106) u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u111 (R u109 Z2440 109) 111),Z5844,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,⟨Z3317,(R (R Z6900 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z736,(R Z4577 u106 106),(R (R Z7814 u64 64) u128 128),Z736⟩,⟨(R u68 Z1864 68),(R Z5491 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2681,Z6142,Z2681,Z2681⟩,⟨Z3596,(R Z7085 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z7297 u30 30),(R u65 Z31 65)⟩,⟨(R u22 Z1082 22),(R Z4934 u15 15),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2072,(R Z5670 u106 106),Z2072,Z2072⟩,⟨(R Z2880 u64 64),(R Z6555 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),Z4206,(R Z7491 u30 30),(R Z302 u15 15)⟩,⟨Z1367,(R Z5041 u15 15),Z1367,Z1367⟩,⟨Z2266,(R Z5759 u106 106),Z2266,Z2266⟩,⟨(R u121 Z3036 121),(R (R Z6792 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4417,(R (R Z7687 u64 64) u128 128),(R Z545 u91 91)⟩,⟨(R u65 Z1689 65),Z5303,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2478 u47 47) u64 64),Z5864,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3388,Z6950,Z3388,Z3388⟩⟩,⟨⟨(R u96 Z790 96),Z4606,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1942,Z5521,Z1942,Z1942⟩,⟨Z2717,Z6218,Z2717,Z2717⟩,⟨Z3672,Z7113,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3874,(R (R Z7352 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,(R Z4968 u15 15),Z1158,Z1158⟩,⟨Z2138,(R Z5695 u114 114),Z2138,Z2138⟩,⟨(R u57 Z2916 57),Z6658,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4314 u91 91),Z7531,(R u4 Z340 4)⟩,⟨Z1476,(R Z5208 u91 91),Z1476,Z1476⟩,⟨(R u111 (R u109 Z2325 109) 111),(R Z5782 u106 106),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R Z3099 u128 128),Z6825,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4502,(R Z7737 u30 30),(R u68 Z583 68)⟩,⟨Z1782,(R Z5443 u91 91),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5990 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3505,(R Z6997 u30 30),Z3505,Z3505⟩⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z4668,(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z1968,Z5540,Z1968,Z1968⟩,⟨(R u117 Z2741 117),Z6302,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3713,Z7140,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4062 u15 15) u91 91),(R Z7401 u30 30),(R u68 Z167 68)⟩,⟨(R Z1207 u32 32),(R Z4999 u15 15),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2191,(R Z5715 u106 106),Z2191,Z2191⟩,⟨(R u121 Z2938 121),Z6725,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4348 u91 91) u114 114),Z7580,(R u68 Z378 68)⟩,⟨Z1571,Z5234,Z1571,Z1571⟩,⟨(R u109 Z2377 109),(R Z5806 u114 114),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3203,(R (R Z6855 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z646 u78 78),Z4550,(R (R Z7775 u64 64) u128 128),(R Z646 u78 78)⟩,⟨(R u4 Z1828 4),(R (R Z5466 u91 91) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,Z6078,Z2658,Z2658⟩,⟨Z3568,Z7056,Z3568,Z3568⟩⟩,⟨⟨(R Z969 u91 91),(R Z4690 u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u111 Z2005 111),Z5558,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2761 53),Z6394,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3762,Z7175,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,Z7259,(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),Z4730,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2053,Z5656,Z2053,Z2053⟩,⟨(R u117 Z2835 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4106 u15 15),(R (R Z7467 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5022 u15 15),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨(R u57 Z3001 57),Z6768,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4396,(R Z7633 u30 30),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 Z1644 96),(R Z5276 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u111 Z2444 111),Z5848,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3335,(R (R Z6916 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u111 Z741 111),(R Z4581 u106 106),(R (R Z7822 u64 64) u128 128),(R u111 Z741 111)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5495 u91 91) u114 114),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2692,Z6153,Z2692,Z2692⟩,⟨Z3613,Z7091,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3840,(R (R Z7306 u64 64) u128 128),Z35⟩,⟨(R (R u22 Z1100 22) u30 30),(R (R Z4954 u15 15) u91 91),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2078,Z5675,Z2078,Z2078⟩,⟨Z2892,Z6581,Z2892,Z2892⟩⟩,⟨⟨Z310,Z4228,Z7496,Z310⟩,⟨(R u26 Z1398 26),(R (R Z5045 u15 15) u114 114),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2276,(R Z5770 u106 106),Z2276,Z2276⟩,⟨Z3072,Z6798,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z554 4),(R Z4473 u106 106),Z7699,(R u4 Z554 4)⟩,⟨Z1706,Z5311,Z1706,Z1706⟩,⟨(R u111 Z2482 111),Z5869,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3428,(R (R Z6958 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u96 Z804 96),Z4613,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1948,(R Z5526 u114 114),Z1948,Z1948⟩,⟨(R u53 Z2723 53),Z6238,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3680,Z7120,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3878,(R Z7360 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1165,(R Z4974 u15 15),Z1165,Z1165⟩,⟨Z2147,Z5699,Z2147,Z2147⟩,⟨(R u57 Z2921 57),Z6674,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4327 u91 91),Z7542,(R u4 Z347 4)⟩,⟨Z1487,(R (R Z5216 u91 91) u114 114),Z1487,Z1487⟩,⟨Z2348,(R Z5786 u106 106),Z2348,Z2348⟩,⟨(R Z3103 u128 128),Z6833,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4514 u106 106),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1797,(R (R Z5448 u91 91) u114 114),Z1797,Z1797⟩,⟨Z2576,Z6014,Z2576,Z2576⟩,⟨Z3533,Z7007,Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z4674 u114 114),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1972,(R (R Z5545 u106 106) u114 114),Z1972,Z1972⟩,⟨(R u117 Z2747 117),Z6322,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3719,Z7148,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4068 u15 15),Z7414,(R u68 Z171 68)⟩,⟨(R u96 Z1226 96),(R Z5003 u15 15),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2210 u47 47),Z5720,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u121 Z2945 121) u125 125),Z6733,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4358 u91 91),(R (R Z7587 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u96 Z1582 96),(R Z5252 u114 114),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z5811,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨(R (R Z3207 u125 125) u128 128),Z6870,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4562 u106 106),Z7783,(R u14 Z657 14)⟩,⟨(R u4 Z1836 4),(R (R Z5471 u91 91) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2663,Z6106,Z2663,Z2663⟩,⟨Z3575,Z7062,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z978 4),Z4696,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u111 Z2011 111),Z5569,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2782 117),(R Z6410 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3778,Z7191,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R (R Z7277 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R Z4925 u15 15),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2061,Z5661,Z2061,Z2061⟩,⟨(R u117 Z2845 117),Z6502,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z225,(R Z4113 u15 15),Z7474,Z225⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z5026 u15 15),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2247,Z5749,Z2247,Z2247⟩,⟨(R u57 Z3011 57),Z6775,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4402,Z7656,(R Z514 u15 15)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5284,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u111 Z2452 111),Z5852,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3352,Z6928,Z3352,Z3352⟩⟩,⟨⟨(R u111 Z747 111),(R Z4586 u106 106),(R (R Z7836 u64 64) u128 128),(R u111 Z747 111)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5499 u91 91),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2700,(R (R Z6166 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3637,Z7099,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3859,Z7323,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,(R (R Z4959 u15 15) u91 91),Z1134,Z1134⟩,⟨Z2082,Z5679,Z2082,Z2082⟩,⟨Z2901,Z6602,Z2901,Z2901⟩⟩,⟨⟨Z328,Z4234,Z7506,Z328⟩,⟨(R u96 Z1438 96),(R Z5049 u15 15),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2289 u106 106),(R (R Z5774 u106 106) u114 114),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3076,Z6809,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z561 4),(R Z4490 u114 114),Z7706,(R u4 Z561 4)⟩,⟨Z1734,(R (R Z5421 u91 91) u106 106),Z1734,Z1734⟩,⟨(R u111 Z2489 111),Z5954,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3455,(R (R Z6970 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z843 65),Z4620,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z5531,Z1957,Z1957⟩,⟨(R u53 Z2728 53),Z6266,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3686,(R Z7128 u30 30),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3882,(R (R Z7369 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1177,(R Z4978 u15 15),Z1177,Z1177⟩,⟨Z2151,Z5704,Z2151,Z2151⟩,⟨(R u57 Z2928 57),Z6694,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4332 u91 91) u106 106),Z7557,(R u68 Z361 68)⟩,⟨(R Z1498 u125 125),Z5224,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2362,Z5797,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6843 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4529 u114 114),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u14 Z605 14)⟩,⟨Z1814,(R (R Z5454 u91 91) u106 106),Z1814,Z1814⟩,⟨Z2613,Z6034,Z2613,Z2613⟩,⟨Z3540,(R (R Z7026 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z938,(R Z4680 u114 114),Z938,Z938⟩,⟨Z1976,(R Z5549 u106 106),Z1976,Z1976⟩,⟨Z2753,Z6342,Z2753,Z2753⟩,⟨Z3726,(R (R Z7157 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4082 u15 15) u106 106),Z7429,Z175⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5008 u15 15),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u111 Z2216 111),Z5724,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2949 57),(R Z6738 u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4365 u91 91),Z7599,(R u65 Z418 65)⟩,⟨(R u96 Z1589 96),Z5257,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u111 Z2432 111),Z5815,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6880 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4567 u106 106) u114 114),(R (R Z7790 u64 64) u128 128),(R u14 Z665 14)⟩,⟨(R u68 Z1851 68),(R Z5476 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,Z6119,Z2668,Z2668⟩,⟨Z3583,Z7070,Z3583,Z3583⟩⟩,⟨⟨(R u4 Z986 4),Z4702,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u111 Z2021 111),(R Z5573 u114 114),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2807 53),Z6434,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3784,Z7202,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R (R Z7289 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),(R Z4930 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2067,(R (R Z5666 u106 106) u114 114),Z2067,Z2067⟩,⟨Z2857,(R (R Z6530 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R Z277 u86 86),(R Z4120 u15 15),(R (R Z7482 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1349,(R Z5037 u15 15),Z1349,Z1349⟩,⟨Z2255,(R Z5754 u106 106),Z2255,Z2255⟩,⟨(R u57 Z3015 57),(R Z6783 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4412,(R (R Z7672 u64 64) u128 128),(R Z540 u91 91)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5296,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2469,(R Z5856 u114 114),Z2469,Z2469⟩,⟨Z3359,Z6940,Z3359,Z3359⟩⟩,⟨⟨Z758,(R Z4600 u114 114),(R (R Z7851 u64 64) u128 128),Z758⟩,⟨Z1933,(R Z5504 u91 91),Z1933,Z1933⟩,⟨(R Z2713 u114 114),Z6186,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3644,(R Z7108 u30 30),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3864,Z7338,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1151,(R (R Z4963 u15 15) u91 91),Z1151,Z1151⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5691,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2909 u128 128),Z6638,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z333,Z4244,Z7517,Z333⟩,⟨(R Z1469 u30 30),(R Z5053 u15 15),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2293,(R (R Z5778 u106 106) u114 114),Z2293,Z2293⟩,⟨Z3092,Z6820,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z574 68),Z4496,Z7723,(R u68 Z574 68)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5426 u91 91),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2498,Z5970,Z2498,Z2498⟩,⟨Z3472,Z6980,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),Z4662,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1964,(R Z5536 u114 114),Z1964,Z1964⟩,⟨(R u53 Z2736 53),Z6286,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3707,(R Z7133 u30 30),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R (R Z7391 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1181,(R Z4995 u15 15),Z1181,Z1181⟩,⟨Z2159,(R Z5708 u106 106),Z2159,Z2159⟩,⟨(R u121 Z2933 121),Z6716,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4342 u91 91),Z7574,(R u68 Z371 68)⟩,⟨Z1553,(R Z5229 u114 114),Z1553,Z1553⟩,⟨(R u14 Z2366 14),Z5801,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6848,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z639,Z4540,(R (R (R Z7768 u30 30) u64 64) u128 128),Z639⟩,⟨Z1818,(R Z5461 u91 91),Z1818,Z1818⟩,⟨Z2639,Z6054,Z2639,Z2639⟩,⟨Z3550,Z7038,Z3550,Z3550⟩⟩,⟨⟨(R Z964 u91 91),(R Z4685 u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1990,Z5554,Z1990,Z1990⟩,⟨(R u53 (R u22 Z2757 22) 53),Z6358,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,⟨Z3758,Z7163,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4095 u15 15),(R (R Z7443 u64 64) u128 128),(R u1 Z182 1)⟩,⟨(R u121 Z1279 121),(R (R Z5012 u15 15) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2222 111),Z5736,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 (R u26 Z2953 26) 57),Z6743,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4373,(R (R Z7604 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R Z1605 u91 91),Z5263,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u111 Z2436 111),(R Z5840 u114 114),(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨(R Z3237 u47 47),Z6892,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z4572 u106 106),Z7798,(R (R u14 Z678 14) u30 30)⟩,⟨(R u68 Z1859 68),(R Z5480 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2675,(R Z6129 u30 30),Z2675,Z2675⟩,⟨Z3591,Z7076,Z3591,Z3591⟩⟩,⟨⟨(R u68 Z999 68),Z4713,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2032,Z5579,Z2032,Z2032⟩,⟨(R u53 Z2817 53),(R Z6454 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3791,(R (R Z7226 u64 64) u128 128),Z3791,Z3791⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33733 ok33733)
