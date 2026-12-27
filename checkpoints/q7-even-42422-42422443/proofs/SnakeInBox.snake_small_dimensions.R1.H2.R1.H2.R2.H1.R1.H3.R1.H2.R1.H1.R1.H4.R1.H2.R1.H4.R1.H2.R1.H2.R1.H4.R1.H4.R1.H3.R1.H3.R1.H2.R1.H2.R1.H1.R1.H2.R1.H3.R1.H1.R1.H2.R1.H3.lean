import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s34868 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 6493992592248802672672) (lf 90117)) (node (lf 2617548835) (lf 1135026961187028997) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 981897974504915022) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 124809335308356) (lf 1941613) (lf 1941613))) (node (node (lf 1384593) (lf 3506559) (lf 120957285564452) (lf 1384593)) (node (lf 12684976293) (lf 1035930179480633402) (lf 12684976293) (lf 12684976293)) (node (lf 130855776895118) (lf 9298194958719975735382) (lf 130855776895118) (lf 130855776895118)) (node (lf 679987) (lf 7010501415318493364236) (lf 679987) (lf 679987))) (node (node (lf 792721505079378060) (lf 1135006070465789957) (lf 882806687403638840) (lf 792721505079378060)) (node (lf 103915996995733) (lf 9371783757939645825076) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 124804099866638) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 828740402130911246) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698143899) (lf 1144026463994478599) (lf 127558113624144) (lf 14698143899)) (node (lf 8523341883) (lf 1008923976758116410) (lf 8523341883) (lf 8523341883)) (node (lf 9003056068993060733092) (lf 1022413883442593828) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277083) (lf 882786896194338836) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597573) (lf 3514795) (lf 828750297735561248) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 138553498591356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 1080987069696573518) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 17181728848) (lf 1941709) (lf 1941709))) (node (node (lf 13624254603) (lf 102265185673274) (lf 1153030367398641702) (lf 13624254603)) (node (lf 1062952877562298508) (lf 123159128031310) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 6107603027) (lf 9372026973210245202010) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 882808890453426188) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 963872580610506757) (lf 108864268386374) (lf 1220629)) (node (lf 12819308695) (lf 1026919677798547508) (lf 12819308695) (lf 12819308695)) (node (lf 15101305051) (lf 124809334915092) (lf 15101305051) (lf 15101305051)) (node (lf 141304359002337) (lf 1153040261392826382) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10403094669) (lf 1080977167783411717) (lf 10403094669) (lf 10403094669)) (node (lf 175925618933792) (lf 8486529196882861523002) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454243941) (lf 1022424878693253158) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408175) (lf 6789122477532624715798) (lf 3408175) (lf 3408175)))) (node (node (node (lf 565253) (lf 3506539) (lf 891800692518862880) (lf 565253)) (node (lf 1384489) (lf 1135033558256893957) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1080981565829988436) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 6051171644292049518604) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187981) (lf 119857371365383) (lf 7305793455477668479024) (lf 1187981)) (node (lf 11142328850567259275278) (lf 1026938373388664918) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 12544308434414017740820) (lf 9372081021903331885156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443580633) (lf 8560262104693537964044) (lf 16443580633) (lf 16443580633))) (node (node (lf 118208171532435) (lf 1080966174210916410) (lf 8560172060188781084734) (lf 118208171532435)) (node (lf 12416622745) (lf 9371972909123995729972) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474209) (lf 1044959918186889238) (lf 141302345474209) (lf 141302345474209)) (node (lf 3383707) (lf 990879888884105236) (lf 3383707) (lf 3383707))) (node (node (lf 846764701211852940) (lf 15033073669) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 55531042086981) (lf 123158993207372) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388489) (lf 124809335144496) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 972880883672088598) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335889) (lf 3309943) (lf 792723699739787300) (lf 335889)) (node (lf 12416524453) (lf 918833290633904180) (lf 12416524453) (lf 12416524453)) (node (lf 1062970472097415308) (lf 1135033558256894036) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153054011731837160) (lf 6493929530858903093260) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973581) (lf 837768495663366196) (lf 140749300170800) (lf 1140973581)) (node (lf 12148170915) (lf 1080989265498603620) (lf 12148170915) (lf 12148170915)) (node (lf 118761685926086) (lf 124807187365900) (lf 118761685926086) (lf 118761685926086)) (node (lf 1007675) (lf 720654011073822734) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 963882476215304199) (lf 107758448410692) (lf 10805780631)) (node (lf 9224227824150620029098) (lf 7896134307331279798330) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 140754333941786) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 1153018271562596372) (lf 3260687) (lf 3260687))) (node (node (lf 720663361889681550) (lf 981902375437156438) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98531217785703672605851654) (lf 9371927886321861476428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 15235252304) (lf 614443) (lf 614443)) (node (lf 3440973) (lf 792718202181648410) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286727) (lf 3211609) (lf 1153011675298037792) (lf 286727)) (node (lf 11208532131) (lf 1144034161046044762) (lf 11208532131) (lf 11208532131)) (node (lf 5973286981) (lf 1144027563506171982) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 140754334285892) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646761) (lf 9060384773) (lf 6789194543922755797030) (lf 1646761)) (node (lf 11879620749) (lf 927853684028194892) (lf 11879620749) (lf 11879620749)) (node (lf 62127843434573) (lf 9372081014206750490710) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007251) (lf 8560027917512914272268) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 1144013270325116980) (lf 120958627741752) (lf 1812127763)) (node (lf 101716973625493) (lf 1008918478797242420) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825607806998102042) (lf 1022405086275698708) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529118) (lf 140750105985038) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14698111115) (lf 113258758045774) (lf 127558113624158) (lf 14698111115)) (node (lf 17114325179) (lf 9298122885732774887482) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 1022425978070679588) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 1153029266679037972) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3457381) (lf 103364831084576) (lf 1597575)) (node (lf 15369281699) (lf 139653010219134) (lf 15369281699) (lf 15369281699)) (node (lf 6107553867) (lf 8855464089352839921742) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 1044959922616074328) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 113260301951054) (lf 7231952435987167510576) (lf 11476885643)) (node (lf 3288686607) (lf 1135020366399242318) (lf 3288686607) (lf 3288686607)) (node (lf 14698602707) (lf 1135032465456332900) (lf 14698602707) (lf 14698602707)) (node (lf 2072821) (lf 140750105968652) (lf 2072821) (lf 2072821))) (node (node (lf 10182981044251920580612) (lf 981886979388424197) (lf 17181409360) (lf 10182981044251920580612)) (node (lf 12013854871) (lf 1008923976355463220) (lf 12013854871) (lf 12013854871)) (node (lf 15101305037) (lf 140752723279892) (lf 15101305037) (lf 15101305037)) (node (lf 17249050865) (lf 140747018584078) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832328845) (lf 1135020364721520718) (lf 14832328845) (lf 14832328845)) (node (lf 13356277955) (lf 9298194943326812946490) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243881) (lf 1022435873809694758) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375413) (lf 8560009908611962896406) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1613957) (lf 3408241) (lf 87967239110688) (lf 1613957)) (node (lf 7046766631) (lf 1144040758250029158) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 1026940568519524436) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 639588119208902668) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5301739535) (lf 15033680007) (lf 882802290296651824) (lf 5301739535)) (node (lf 925745) (lf 1144031963700510806) (lf 925745) (lf 925745)) (node (lf 52232775721031) (lf 9372081028500401651824) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248886969) (lf 1153049057351761932) (lf 17248886969) (lf 17248886969))) (node (node (lf 1253401) (lf 1135009369739460666) (lf 120959030394942) (lf 1253401)) (node (lf 12416622761) (lf 9372080995515052818484) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214430691488) (lf 1022407285701640218) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3260681) (lf 7010501419716539875348) (lf 3260681) (lf 3260681))) (node (node (lf 990895282450497676) (lf 125351037140997) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 125907840344261) (lf 1135019264605585484) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145129) (lf 1022424879901212728) (lf 16175145129) (lf 16175145129)) (node (lf 3473729) (lf 990896381692985366) (lf 3473729) (lf 3473729)))) (node (node (node (lf 598057) (lf 3375485) (lf 990893084097576996) (lf 598057)) (node (lf 15637881001) (lf 123157383200820) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 1144052852273938516) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011731804336) (lf 1153003977374351372) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 2214731789) (lf 98964972666932) (lf 140752253747248) (lf 2214731789)) (node (lf 1466515) (lf 1135033560538775654) (lf 1466515) (lf 1466515)) (node (lf 118211594469526) (lf 1022425976460066828) (lf 118211594469526) (lf 118211594469526)) (node (lf 2056379) (lf 738668409583337486) (lf 2056379) (lf 2056379))) (node (node (lf 14563877013) (lf 123158993608780) (lf 140750642462788) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 8855364999165921312826) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 64328208785445) (lf 1022418281220735008) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227925) (lf 8560117993903508357140) (lf 3227925) (lf 3227925))) (node (node (lf 855771350710796430) (lf 1026938371845161046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023060679) (lf 1135030265090900044) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056429) (lf 15235252318) (lf 2056429) (lf 2056429)) (node (lf 3457359) (lf 1153022670011826202) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 6789194540624220913696) (lf 548875)) (node (lf 12013854883) (lf 125359358771207) (lf 12013854883) (lf 12013854883)) (node (lf 7047159881) (lf 9298122896727891165262) (lf 7047159881) (lf 7047159881)) (node (lf 16980517101) (lf 124807858077766) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812045835) (lf 131950455947269) (lf 1153018272770555942) (lf 1812045835)) (node (lf 12684927117) (lf 123158993813580) (lf 12684927117) (lf 12684927117)) (node (lf 62127843418185) (lf 1135030266030424154) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056371) (lf 7969786150348663422988) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 918836587491065914) (lf 140752253812792) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 9298077846437966217268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 120410684874907) (lf 124807187431444) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457101795695841518534718) (lf 882783598598979598) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 102815008776331) (lf 123159127375877) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228325425) (lf 8855419042361449857082) (lf 4228325425) (lf 4228325425)) (node (lf 131407277777063) (lf 1022435873675477028) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457315) (lf 140752253517844) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1335443) (lf 3424615) (lf 7231979448788838760480) (lf 1335443)) (node (lf 8412526037914533249156) (lf 1080989262411497477) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980291) (lf 9371981930616901648462) (lf 13758980291) (lf 13758980291)) (node (lf 909415) (lf 127558584336488) (lf 909415) (lf 909415))) (node (node (lf 1206973497100812292) (lf 10604290132) (lf 1153022671488221232) (lf 1206973497100812292)) (node (lf 4228210727) (lf 15033679956) (lf 4228210727) (lf 4228210727)) (node (lf 14698569875) (lf 1144040764222718054) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 7305793435686459179020) (lf 16980549813) (lf 16980549813))) (node (node (lf 810731505810817156) (lf 123157785649210) (lf 14765490270) (lf 810731505810817156)) (node (lf 101167016493206) (lf 8855419039062914973748) (lf 101167016493206) (lf 101167016493206)) (node (lf 52232909938767) (lf 1022408384944848918) (lf 52232909938767) (lf 52232909938767)) (node (lf 1157564759124345056) (lf 7969669061156398088212) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 14832378005) (lf 117653516222469) (lf 14832378005) (lf 14832378005)) (node (lf 14161600707) (lf 9372080998813587701818) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960214593576) (lf 140752723427366) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3277113) (lf 7010555464011580047382) (lf 3277113) (lf 3277113)))) (node (node (node (lf 319495) (lf 3539313) (lf 140752253616160) (lf 319495)) (node (lf 3825606697) (lf 1135039056553410672) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 1144034160575987796) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510992432) (lf 6493920523659648335884) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113810124972175) (lf 126454441230343) (lf 990900781484392496) (lf 113810124972175)) (node (lf 16174686353) (lf 1135026963469008986) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1022399588180606988) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753864818872) (lf 1153002877996924942) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 5972893719) (lf 1144016568994218042) (lf 140752253861950) (lf 5972893719)) (node (lf 11584834533905444192282) (lf 8043699252721969889338) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 827491) (lf 1022424877887946778) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 8560027921910960783380) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282395) (lf 131948912214021) (lf 105014166282395) (lf 105014166282395)) (node (lf 1026932878448541828) (lf 8486466156383682871372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1007725) (lf 1022435875017654328) (lf 1007725) (lf 1007725)) (node (lf 3260741) (lf 140747555340310) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253511) (lf 3473789) (lf 7231979450987862016036) (lf 1253511)) (node (lf 352267) (lf 1144013272002838580) (lf 352267) (lf 352267)) (node (lf 100949364644900102929465414) (lf 9371927891819419615318) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958547) (lf 6789122472035066576908) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 123157382332421) (lf 103366441697336) (lf 5436088337)) (node (lf 29140480991253) (lf 1144052854421438588) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549287205854838808) (lf 124803965763596) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 208915598884980) (lf 747675608838094862) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1269787) (lf 1035940071326973957) (lf 140750776565830) (lf 1269787)) (node (lf 16980091067) (lf 981886979388637242) (lf 16980091067) (lf 16980091067)) (node (lf 107598678058756990325784612) (lf 1022425977802244128) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162391) (lf 120958896734228) (lf 3162391) (lf 3162391))) (node (node (lf 10805829777) (lf 1080981567373705302) (lf 10805829777) (lf 10805829777)) (node (lf 127008023109831) (lf 9298185946023162839116) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056431) (lf 1022424880303865918) (lf 2056431) (lf 2056431)) (node (lf 3244369) (lf 1153025968546758682) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 990888685782564896) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 131956428824688) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564270277) (lf 9298140911126400680014) (lf 14564270277) (lf 14564270277)) (node (lf 15906676941) (lf 124809065988176) (lf 15906676941) (lf 15906676941))) (node (node (lf 2885902347) (lf 139646903238663) (lf 140750106181670) (lf 2885902347)) (node (lf 846773498378748044) (lf 1144026466142371916) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12396716465226540187664) (lf 9371972930014716657754) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1126034062429536434) (lf 7305739392490930634764) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14161207443) (lf 927843786880041018) (lf 120959433932868) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 8486430114392524308532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224362949183415074970) (lf 1022425976996937748) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140754603163838) (lf 1153030365788028942) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 10805797013) (lf 1026933971449659397) (lf 10805797013) (lf 10805797013)) (node (lf 1441185969377509408) (lf 1035951072080609338) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1071984270166999206) (lf 140754334023716) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3309861) (lf 8559982887014198624278) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3309929) (lf 1153025968949411872) (lf 1089541)) (node (lf 10847144904496058220550) (lf 1135032459483644004) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698537163) (lf 981902372551442516) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 17181728862) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 117658348077063) (lf 140750106263600) (lf 9731940491)) (node (lf 11142328850567661961254) (lf 138549069316180) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 12544308436063486623812) (lf 9298194966416557129828) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798679) (lf 1153029266142167052) (lf 7986798679) (lf 7986798679))) (node (node (lf 1252047977019793414) (lf 1035930177802911802) (lf 140753059151976) (lf 1252047977019793414)) (node (lf 3825639465) (lf 1035951071677956148) (lf 3825639465) (lf 3825639465)) (node (lf 1576312102422495310) (lf 124804636737558) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3260675) (lf 6789122476433113088020) (lf 3260675) (lf 3260675))) (node (node (lf 12684796045) (lf 119852807913477) (lf 12684796045) (lf 12684796045)) (node (lf 46734412128323) (lf 8855365009061525962828) (lf 46734412128323) (lf 46734412128323)) (node (lf 132506789404873) (lf 1022424879364341808) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 828744800177422358) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3473779) (lf 7231871364596804927524) (lf 1368199)) (node (lf 11879653543) (lf 1144052852743716988) (lf 11879653543) (lf 11879653543)) (node (lf 990904631520952460) (lf 138553498501204) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192074417) (lf 8559955859918876213260) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 927820697673220230) (lf 138549069406332) (lf 972874282441506864) (lf 927820697673220230)) (node (lf 3557187619) (lf 131956429013104) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 738667312957390860) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 1153006176531857422) (lf 2056315) (lf 2056315))) (node (node (lf 3825475609) (lf 112155823800325) (lf 891820484667686980) (lf 3825475609)) (node (lf 11585104749883086422042) (lf 8855355991966666555450) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876195) (lf 124809334964250) (lf 1876195) (lf 1876195)) (node (lf 3326221) (lf 7010555462912068419604) (lf 3326221) (lf 3326221))) (node (node (lf 87421577519247) (lf 139646433132549) (lf 87421577519247) (lf 87421577519247)) (node (lf 56630151028807) (lf 1008926176989364300) (lf 56630151028807) (lf 56630151028807)) (node (lf 909387) (lf 124807321976894) (lf 909387) (lf 909387)) (node (lf 3260743) (lf 6493974574551758274586) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253509) (lf 3383707) (lf 1153025969217847332) (lf 1253509)) (node (lf 12550758563) (lf 963872585442574394) (lf 12550758563) (lf 12550758563)) (node (lf 131405532684431) (lf 1135030265761988694) (lf 131405532684431) (lf 131405532684431)) (node (lf 974931) (lf 8560009903114404757516) (lf 974931) (lf 974931))) (node (node (lf 11879456911) (lf 1026919677798285319) (lf 855785089639366712) (lf 11879456911)) (node (lf 11363716796102272647188) (lf 7896044232040197341236) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564384921) (lf 1022405085873045518) (lf 14564384921) (lf 14564384921)) (node (lf 141304224719037) (lf 792711605111881742) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1270064574753816586) (lf 1135019264605519877) (lf 1153049061244076102) (lf 1270064574753816586)) (node (lf 16980091061) (lf 1080966172667183162) (lf 16980091061) (lf 16980091061)) (node (lf 134705543946405) (lf 1044959918857977888) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326231) (lf 855765298430066708) (lf 3326231) (lf 3326231))) (node (node (lf 15100813465) (lf 1144031962022789206) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489772093574) (lf 9371981929517390020684) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859755) (lf 140752723623998) (lf 1859755) (lf 1859755)) (node (lf 3424597) (lf 1044956070164627482) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 7010501426313609642016) (lf 548869)) (node (lf 2885984291) (lf 1135026961791287386) (lf 2885984291) (lf 2885984291)) (node (lf 5973286983) (lf 123159127425102) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 124807723860036) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646737) (lf 3539327) (lf 140748494864420) (lf 1646737)) (node (lf 11476967565) (lf 1080966175754420282) (lf 11476967565) (lf 11476967565)) (node (lf 130855776862350) (lf 9371981935014948159574) (lf 130855776862350) (lf 130855776862350)) (node (lf 111830139851395718072385586) (lf 7231862344203410636812) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 1135006071070359604) (lf 8560172056890246201400) (lf 1204243)) (node (lf 99517816152213) (lf 7600977391653600460852) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696389844703002698) (lf 124809334865934) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445872513899808129212) (lf 1153022669206519822) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550627475) (lf 1144026464598868044) (lf 17181671504) (lf 12550627475)) (node (lf 1040447) (lf 8412679170193105797178) (lf 1040447) (lf 1040447)) (node (lf 9003074083391570215076) (lf 1022418281489170468) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178785) (lf 7969876226739257507860) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1138823) (lf 3375461) (lf 990893083829141536) (lf 1138823)) (node (lf 10773348927598900822020) (lf 139653010145285) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302231115) (lf 1135030265225117774) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 17181925456) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 102265185689658) (lf 1044926379995037734) (lf 10403045515)) (node (lf 1062952877964951692) (lf 1026933975342153806) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6107619411) (lf 9372081016405773746266) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 103363488907276) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801122323) (lf 963872583764852794) (lf 140750777450566) (lf 46732801122323)) (node (lf 12416508055) (lf 1080962874132299828) (lf 12416508055) (lf 12416508055)) (node (lf 14832853197) (lf 124804502634516) (lf 14832853197) (lf 14832853197)) (node (lf 17249067249) (lf 120955809284110) (lf 17249067249) (lf 17249067249))) (node (node (lf 12684845205) (lf 1080977169192976462) (lf 12684845205) (lf 12684845205)) (node (lf 1597507) (lf 9298185936127558189114) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 1022425978204897318) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440943) (lf 720658409120333846) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1155205) (lf 3539307) (lf 8560181050895361425440) (lf 1155205)) (node (lf 2751782949) (lf 1135033558861054054) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 1135024762163740756) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718415) (lf 7231763265011608305676) (lf 17114718415) (lf 17114718415))) (node (node (lf 13758505101) (lf 119857371734106) (lf 882802289357127728) (lf 13758505101)) (node (lf 1450033) (lf 1035945572643422294) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486509076) (lf 9298240003512342544486) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16443580601) (lf 1044956069225103372) (lf 16443580601) (lf 16443580601))) (node (node (lf 14429642899) (lf 1135009369000722437) (lf 1153029269497610302) (lf 14429642899)) (node (lf 1515701) (lf 9298194940028278063156) (lf 1515701) (lf 1515701)) (node (lf 141302345441441) (lf 140752723296278) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178761) (lf 8560009907512451268628) (lf 3178761) (lf 3178761))) (node (node (lf 990879889287708812) (lf 15033475156) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 97926090784102505085681668) (lf 1026932871938080844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241481) (lf 140752723509296) (lf 15638241481) (lf 15638241481)) (node (lf 3375425) (lf 120958896750614) (lf 3375425) (lf 3375425)))) (node (node (node (lf 598033) (lf 3449251) (lf 8560081973902582349860) (lf 598033)) (node (lf 15637749925) (lf 927840489888661556) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 1144040757645852756) (lf 1695823) (lf 1695823)) (node (lf 9445818464107210014896) (lf 7231799293808627335180) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214731791) (lf 927840488210939956) (lf 990910677089189936) (lf 2214731791)) (node (lf 12148170899) (lf 1135032461027147876) (lf 12148170899) (lf 12148170899)) (node (lf 118761685926038) (lf 1022421578413490188) (lf 118761685926038) (lf 118761685926038)) (node (lf 2072827) (lf 990879888481452046) (lf 2072827) (lf 2072827))) (node (node (lf 12416393367) (lf 963882479503720524) (lf 1044942872669454404) (lf 12416393367)) (node (lf 9224227824150620029082) (lf 8043708259921224646714) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930430971941) (lf 1022407286104293408) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326223) (lf 7010591491709087449108) (lf 3326223) (lf 3326223))) (node (node (lf 855771900802187414) (lf 981902372551442439) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 98531217821735768226848774) (lf 1026943874033811532) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133264657432618) (lf 124809066807384) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457357) (lf 990888685379911706) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548871) (lf 3227993) (lf 6789149504627947126816) (lf 548871)) (node (lf 11476967587) (lf 1144034160575987719) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 1008923978100293710) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 124807857963078) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767374980) (lf 117656804573189) (lf 846773498109362214) (lf 7379454317793767374980)) (node (lf 15906250917) (lf 112160789921868) (lf 15906250917) (lf 15906250917)) (node (lf 44535523155985) (lf 1026943874973335642) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007219) (lf 1153011673955860492) (lf 2007219) (lf 2007219))) (node (node (lf 3422773267) (lf 1144013269854748679) (lf 101161378644024) (lf 3422773267)) (node (lf 134702591025301) (lf 8412634130898297126964) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439179) (lf 1022408384810631188) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093884496544902529086) (lf 855761999895183374) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698373275) (lf 963883575726948357) (lf 17181671518) (lf 14698373275)) (node (lf 140200551866527) (lf 9371909862027747311674) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 90166597910564) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293473) (lf 120956211822612) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1204363) (lf 3506533) (lf 120958896832544) (lf 1204363)) (node (lf 12148088997) (lf 1035953265466703877) (lf 12148088997) (lf 12148088997)) (node (lf 6107521091) (lf 9298185947122674466894) (lf 6107521091) (lf 6107521091)) (node (lf 925807) (lf 140752723837016) (lf 925807) (lf 925807))) (node (node (lf 13624369291) (lf 113260301500423) (lf 828759093828583472) (lf 13624369291)) (node (lf 4228259879) (lf 1144027565653999694) (lf 4228259879) (lf 4228259879)) (node (lf 14430134467) (lf 1144039664711090276) (lf 14430134467) (lf 14430134467)) (node (lf 2007269) (lf 7231979437793722482700) (lf 2007269) (lf 2007269))) (node (node (lf 10182981059645284720644) (lf 981886982274367546) (lf 120960776110168) (lf 10182981059645284720644)) (node (lf 12819161239) (lf 8412679166894570913844) (lf 12819161239) (lf 12819161239)) (node (lf 16980386013) (lf 140754333892628) (lf 16980386013) (lf 16980386013)) (node (lf 17249050849) (lf 1153049057485979662) (lf 17249050849) (lf 17249050849))) (node (node (lf 14832607387) (lf 1135020364117164039) (lf 14832607387) (lf 14832607387)) (node (lf 13624713411) (lf 9371981919621785370682) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 124809335062566) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424565) (lf 1153009475603660822) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3441009) (lf 1044923081460154400) (lf 1105927)) (node (lf 3288670245) (lf 1135039055815114757) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386436) (lf 1035947767908483156) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856716849) (lf 1152999579327774732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5301723147) (lf 125354929856612) (lf 8560172052492199690288) (lf 5301723147)) (node (lf 7583703081) (lf 123159933337690) (lf 7583703081) (lf 7583703081)) (node (lf 65427317923927) (lf 17181925475) (lf 65427317923927) (lf 65427317923927)) (node (lf 17248755897) (lf 6051198666989325418510) (lf 17248755897) (lf 17248755897))) (node (node (lf 1677910037) (lf 1144016568389681157) (lf 140750239694910) (lf 1677910037)) (node (lf 12416622745) (lf 7600977394952135344186) (lf 12416622745) (lf 12416622745)) (node (lf 140752589652128) (lf 1022413882771505178) (lf 140752589652128) (lf 140752589652128)) (node (lf 3293449) (lf 7231862348601457147924) (lf 3293449) (lf 3293449))) (node (node (lf 990895282853150860) (lf 125353251864660) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 918844288368394372) (lf 1144026463994544204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8855486620552901755048) (lf 1022425979412856888) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522881) (lf 1153025968278323222) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605869320014184452) (lf 3391869) (lf 8560118002699601379364) (lf 79791760605869320014184452)) (node (lf 8560118009301034123428) (lf 1035926880945750068) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61029271347279) (lf 1008926177660452950) (lf 61029271347279) (lf 61029271347279)) (node (lf 1153054011597586608) (lf 6051252709085342334988) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 3288473613) (lf 98961684070407) (lf 140749300285488) (lf 3288473613)) (node (lf 12550824099) (lf 1144040759793533030) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 124803965648908) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 1153011674090078222) (lf 2072701) (lf 2072701))) (node (node (lf 12416458905) (lf 123158993625164) (lf 1153049061109858372) (lf 12416458905)) (node (lf 12685107381) (lf 9298086856935755857978) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280644) (lf 124807187529760) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 1153022669609173012) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 1035945568885194757) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 1144037464345657420) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941707) (lf 127558584074344) (lf 1941707) (lf 1941707)) (node (lf 3490127) (lf 120958896783386) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 7231916398394055458848) (lf 286739)) (node (lf 12013887651) (lf 125359359058020) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 1008926177123582030) (lf 13490512069) (lf 13490512069)) (node (lf 16175177933) (lf 1044959921408114758) (lf 16175177933) (lf 16175177933))) (node (node (lf 2885787659) (lf 138547525812229) (lf 8560118003799113007142) (lf 2885787659)) (node (lf 15906349221) (lf 1035940075085283404) (lf 15906349221) (lf 15906349221)) (node (lf 62127843418129) (lf 1144037465285181530) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859795) (lf 990888684440387596) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 918836583665713159) (lf 104466221760574) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 9371864822732938641460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126020867820241098) (lf 1022421578950361108) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304358887615) (lf 8560172033800502018062) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 120407194820747) (lf 123159127826510) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228325409) (lf 9298140900131284402234) (lf 4228325409) (lf 4228325409)) (node (lf 128108608413863) (lf 124809335046180) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195173) (lf 140747421237268) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3457383) (lf 855771895499833376) (lf 1597587)) (node (lf 1368103) (lf 1080989263820882020) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 9298239990318203011150) (lf 14698520779) (lf 14698520779)) (node (lf 8523735119) (lf 17181728988) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887797105876965343236) (lf 10604306516) (lf 855787295105073200) (lf 9887797105876965343236)) (node (lf 4228210703) (lf 125354929586260) (lf 4228210703) (lf 4228210703)) (node (lf 981902380672499858) (lf 1135039062526099568) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443547829) (lf 882782498147827724) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 123157785665594) (lf 127558114312296) (lf 1237015)) (node (lf 104465954029718) (lf 9298140896832749518900) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825364451415) (lf 124807187447830) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 1153003977911222292) (lf 3162371) (lf 3162371))) (node (node (lf 12684894349) (lf 117656670355540) (lf 12684894349) (lf 12684894349)) (node (lf 14161633475) (lf 927853679062138956) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404901) (lf 140754334040102) (lf 132506789404901) (lf 132506789404901)) (node (lf 3326265) (lf 792716003158392854) (lf 3326265) (lf 3326265)))) (node (node (node (lf 581639) (lf 3359091) (lf 140748226543648) (lf 581639)) (node (lf 7046832169) (lf 1144046255673950320) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849541) (lf 125359358771284) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510795824) (lf 7231790286609372577804) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113810124955787) (lf 131951999623280) (lf 891809489551409200) (lf 113810124955787)) (node (lf 131953274978448) (lf 1144034162723766362) (lf 131953274978448) (lf 131953274978448)) (node (lf 103367511432038939215151174) (lf 1022401787203895308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753864687800) (lf 6124994650483552600078) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 2214797333) (lf 927853678659469317) (lf 140750239809598) (lf 2214797333)) (node (lf 11585104751532957909034) (lf 1008918479199895610) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843875) (lf 1022425977399590938) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 1153011674492731412) (lf 3244301) (lf 3244301))) (node (node (lf 88521357582479) (lf 131950321729620) (lf 88521357582479) (lf 88521357582479)) (node (lf 1026932878649892996) (lf 8855401037858544992332) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893003) (lf 124809335210040) (lf 893003) (lf 893003)) (node (lf 3342661) (lf 140752253534230) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384583) (lf 3506557) (lf 855774094523088932) (lf 1384583)) (node (lf 1400995) (lf 918836589168787514) (lf 1400995) (lf 1400995)) (node (lf 100949364581849158054887438) (lf 1026943874704900182) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958515) (lf 7231844329804901122060) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 123157382996020) (lf 103366441812024) (lf 5436219409)) (node (lf 31339638464533) (lf 7527109350565335220276) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549287205720621080) (lf 1044959917515800588) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 208915598884972) (lf 1153012773601722382) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 50031738707987) (lf 1035940073407561804) (lf 120959567380550) (lf 50031738707987)) (node (lf 16980091067) (lf 123157785247802) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076771388835266596) (lf 124805307826208) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 1044938477575929876) (lf 3211543) (lf 3211543))) (node (node (lf 15100813471) (lf 1135024762163740677) (lf 15100813471) (lf 15100813471)) (node (lf 7896134315035445444742) (lf 9371972922318135263308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958091) (lf 104460249071678) (lf 1958091) (lf 1958091)) (node (lf 3260753) (lf 1153029267081691162) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 8560081971703559094304) (lf 1138821)) (node (lf 55528894308389) (lf 138553498501125) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012101) (lf 9371927887421373104206) (lf 15638012101) (lf 15638012101)) (node (lf 1941733) (lf 15235514448) (lf 1941733) (lf 1941733))) (node (node (lf 5033385995) (lf 98966650126341) (lf 1153029267886997542) (lf 5033385995)) (node (lf 1062952877965000868) (lf 113260301549646) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12396716465226405969936) (lf 9298194960918998990938) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007157) (lf 828739302619283468) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 102260219002885) (lf 140750643232836) (lf 12013756563)) (node (lf 12819308723) (lf 9298086853637220974644) (lf 12819308723) (lf 12819308723)) (node (lf 1126020317460381850) (lf 81370504888340) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153061709118554302) (lf 120955809169422) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10805797005) (lf 1026933973798649934) (lf 10805797005) (lf 10805797005)) (node (lf 175926021652528) (lf 1080987068354396218) (lf 175926021652528) (lf 175926021652528)) (node (lf 1044962122311188646) (lf 1022413883576811558) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3162407) (lf 1153006177068728342) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106501) (lf 3359083) (lf 882793493264105504) (lf 106501)) (node (lf 15503532199) (lf 1144039658604183652) (lf 15503532199) (lf 15503532199)) (node (lf 13893197963) (lf 123159664312404) (lf 13893197963) (lf 13893197963)) (node (lf 17114734831) (lf 17181925470) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155211) (lf 117658348478550) (lf 855780691592855600) (lf 1155211)) (node (lf 11142328842870677880846) (lf 139648580960340) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 12544182333624451366932) (lf 9371981942711529554020) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1684415537855905878) (lf 120955674951692) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 10671562903) (lf 1035930177937129530) (lf 882809985938522174) (lf 10671562903)) (node (lf 3825639449) (lf 1080987067951743028) (lf 3825639449) (lf 3825639449)) (node (lf 1576329145188270158) (lf 1022435872735952918) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3416479) (lf 7231844334202947633172) (lf 3416479) (lf 3416479))) (node (node (lf 14832279693) (lf 119855693643860) (lf 14832279693) (lf 14832279693)) (node (lf 55530505150531) (lf 9298086866831360507980) (lf 55530505150531) (lf 55530505150531)) (node (lf 132506789404841) (lf 96763667677232) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473723) (lf 990893083158052886) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3506547) (lf 747687703466000420) (lf 1630343)) (node (lf 12416524455) (lf 1144052852273938439) (lf 12416524455) (lf 12416524455)) (node (lf 1062962225558880396) (lf 139653010145364) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419363505) (lf 1153002877862707212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 927828394321764486) (lf 139648581017726) (lf 120958090870832) (lf 927828394321764486)) (node (lf 3557187603) (lf 138553498779772) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 1022408384273760268) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024123) (lf 6051252710184853962766) (lf 1024123) (lf 1024123))) (node (node (lf 5972959257) (lf 112159112200268) (lf 8560181070686570725444) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 9298077849736501100602) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 1044959918455324698) (lf 1892579) (lf 1892579)) (node (lf 3162383) (lf 7231916391796985692180) (lf 3162383) (lf 3162383))) (node (node (lf 105014032031895) (lf 139646903238740) (lf 105014032031895) (lf 105014032031895)) (node (lf 56630151012419) (lf 8412697194487219961932) (lf 56630151012419) (lf 56630151012419)) (node (lf 909355) (lf 124807724630084) (lf 909355) (lf 909355)) (node (lf 3342663) (lf 720660608143589402) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384581) (lf 3408255) (lf 7305793448880598712356) (lf 1384581)) (node (lf 12550758539) (lf 981886983952089146) (lf 12550758539) (lf 12550758539)) (node (lf 130855776895174) (lf 1144037465016746070) (lf 130855776895174) (lf 130855776895174)) (node (lf 974899) (lf 1153009474932572172) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 1035926877187244037) (lf 990896383974686776) (lf 10805715085)) (node (lf 11363716797751741415444) (lf 1008908583192444980) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 15101272265) (lf 124807187382286) (lf 15101272265) (lf 15101272265)) (node (lf 141304224522429) (lf 990888684574605326) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10671579283) (lf 1135019265209892940) (lf 120960775290960) (lf 10671579283)) (node (lf 2072765) (lf 1135009369000935482) (lf 2072765) (lf 2072765)) (node (lf 9003074085041039229124) (lf 140752723378208) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162395) (lf 990896381558767636) (lf 3162395) (lf 3162395))) (node (node (lf 15100813457) (lf 1144031962157006934) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 9298239989218691383372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056395) (lf 1022425980218163268) (lf 2056395) (lf 2056395)) (node (lf 3473749) (lf 140752253567002) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 90119) (lf 3473751) (lf 7231862355198526914592) (lf 90119)) (node (lf 3422904355) (lf 1135026961925505114) (lf 3422904355) (lf 3422904355)) (node (lf 7047028807) (lf 1080977167783460942) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 1044959921273897028) (lf 8389533805) (lf 8389533805))) (node (node (lf 1384601) (lf 112159246352389) (lf 8560262117887677497380) (lf 1384601)) (node (lf 12684976269) (lf 1135009371282964538) (lf 12684976269) (lf 12684976269)) (node (lf 1071970524325265550) (lf 9298239994716249522262) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056437) (lf 7305649320498383061004) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 1135006070465789959) (lf 1153029269094957112) (lf 1543675923)) (node (lf 103916265447589) (lf 918833285667848244) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696389844703002650) (lf 140752723230734) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9335178535360133824700) (lf 855787292823371790) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698111123) (lf 113255335444485) (lf 17180639312) (lf 14698111123)) (node (lf 8523341883) (lf 8486466146488078221370) (lf 8523341883) (lf 8523341883)) (node (lf 65428391796839) (lf 124807187562532) (lf 65428391796839) (lf 65428391796839)) (node (lf 3211553) (lf 990899680093700116) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204359) (lf 3391845) (lf 8560118000500578123808) (lf 1204359)) (node (lf 10773348927599102173188) (lf 139653010202750) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 6107537483) (lf 1144037464479875150) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 124809335472216) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 112160790323276) (lf 120957419896870) (lf 11476787339)) (node (lf 3288686631) (lf 1035941174596911182) (lf 3288686631) (lf 3288686631)) (node (lf 6107586627) (lf 1035953273654001764) (lf 6107586627) (lf 6107586627)) (node (lf 7852564533) (lf 120958896668684) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801155093) (lf 963872580610506759) (lf 14765490256) (lf 46732801155093)) (node (lf 12819259559) (lf 1135006070466052148) (lf 12819259559) (lf 12819259559)) (node (lf 16980353243) (lf 1044959918052671508) (lf 16980353243) (lf 16980353243)) (node (lf 17249067233) (lf 1044956069359321102) (lf 17249067233) (lf 17249067233))) (node (node (lf 14832328853) (lf 1080977169327194190) (lf 14832328853) (lf 14832328853)) (node (lf 4765294659) (lf 9371972912422530613306) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 91266109538342) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457327) (lf 7969714098252183502870) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1220741) (lf 3285391) (lf 1153030366995988512) (lf 1220741)) (node (lf 3288670247) (lf 1144040757645852677) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 1144031961552699476) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262788341966) (lf 7305550241306580729868) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1679501) (lf 15033679877) (lf 7969876242132420296752) (lf 1679501)) (node (lf 401449) (lf 1080981568917209174) (lf 401449) (lf 401449)) (node (lf 1761367) (lf 9372026979807314968678) (lf 1761367) (lf 1761367)) (node (lf 16443449529) (lf 140752253452300) (lf 16443449529) (lf 16443449529))) (node (node (lf 14429708439) (lf 1135009369605242938) (lf 990900782423916606) (lf 14429708439)) (node (lf 1515689) (lf 9298239976024551850036) (lf 1515689) (lf 1515689)) (node (lf 140752589652184) (lf 140754333909014) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211529) (lf 1153009475469443092) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853200020) (lf 15033073671) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 97926681115943860034904068) (lf 1035940071327039564) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638241449) (lf 140754334122032) (lf 15638241449) (lf 15638241449)) (node (lf 3408193) (lf 103364160110614) (lf 3408193) (lf 3408193)))) (node (node (node (lf 335897) (lf 3187075) (lf 1153018272636338212) (lf 335897)) (node (lf 12416589993) (lf 98966650388532) (lf 12416589993) (lf 12416589993)) (node (lf 44535523139599) (lf 1135039055815114836) (lf 44535523139599) (lf 44535523139599)) (node (lf 1085498367919587504) (lf 675616915288408076) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473615) (lf 927840488345157684) (lf 1153040263674527792) (lf 3288473615)) (node (lf 1532083) (lf 1144039660281905252) (lf 1532083) (lf 1532083)) (node (lf 972895731106496662) (lf 1022424876948422668) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089211) (lf 1153009475066789902) (lf 2089211) (lf 2089211))) (node (node (lf 14563877015) (lf 981896874993221637) (lf 8560262135479863541828) (lf 14563877015)) (node (lf 9224227824150619963546) (lf 1008919578711539770) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 1022408385615937568) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 828743700665794580) (lf 3178773) (lf 3178773))) (node (node (lf 855771900802187406) (lf 981902375571374166) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 118211393167559) (lf 1035951073288568908) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958125) (lf 15235514556) (lf 1958125) (lf 1958125)) (node (lf 3490125) (lf 1153018271965249562) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 7305658338692754096160) (lf 155659)) (node (lf 12013838499) (lf 1144034161180262490) (lf 12013838499) (lf 12013838499)) (node (lf 5973352521) (lf 8412679181188222074958) (lf 5973352521) (lf 5973352521)) (node (lf 8389501005) (lf 1022435875957178438) (lf 8389501005) (lf 8389501005))) (node (node (lf 1138699) (lf 119855827861509) (lf 7969786164642314584102) (lf 1138699)) (node (lf 12685025421) (lf 963882481047224396) (lf 12685025421) (lf 12685025421)) (node (lf 62127843434569) (lf 1035951074228093018) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056419) (lf 7231916387398939181068) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 1144013270459334708) (lf 140749837041720) (lf 10134659219)) (node (lf 103915996881045) (lf 8486421107193269551156) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733439131) (lf 792714904921833492) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544902398014) (lf 7305793436785970806798) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 102815008776339) (lf 963883579015348302) (lf 140753059414120) (lf 102815008776339)) (node (lf 17114325151) (lf 1008926175781404730) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798886) (lf 124805576261668) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326241) (lf 140747421122580) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335435) (lf 3359079) (lf 103364831199264) (lf 1335435)) (node (lf 15369314469) (lf 1035953267547095140) (lf 15369314469) (lf 15369314469)) (node (lf 6107521035) (lf 9371972923417646891086) (lf 6107521035) (lf 6107521035)) (node (lf 8523735143) (lf 140754334449752) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 113260301967438) (lf 990893084902883376) (lf 7453250302387237781643)) (node (lf 3288653839) (lf 117658348077140) (lf 3288653839) (lf 3288653839)) (node (lf 14430134419) (lf 1080990369439416422) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 990896381021896716) (lf 2007221) (lf 2007221))) (node (node (lf 12147925139) (lf 981886982408585274) (lf 118759873036376) (lf 12147925139)) (node (lf 104465954128038) (lf 9298122882434240004148) (lf 104465954128038) (lf 104465954128038)) (node (lf 16980353229) (lf 1022405086409916438) (lf 16980353229) (lf 16980353229)) (node (lf 141304224686305) (lf 5903633724897170210836) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10805747853) (lf 1135020364855738446) (lf 10805747853) (lf 10805747853)) (node (lf 14161584323) (lf 9298239979323086733370) (lf 14161584323) (lf 14161584323)) (node (lf 13282128667113555558440) (lf 124805710594086) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506485) (lf 7305658333195195957270) (lf 3506485) (lf 3506485)))) (node (node (node (lf 122887) (lf 3457393) (lf 140748226428960) (lf 122887)) (node (lf 3825541157) (lf 1135039056419192944) (lf 3825541157) (lf 3825541157)) (node (lf 100344827885064449117683724) (lf 1080983764853276756) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129454063665) (lf 5903624713299868942348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9961593089371192508422) (lf 126454441230341) (lf 1153029268558086192) (lf 9961593089371192508422)) (node (lf 7583703057) (lf 1035947771666677850) (lf 7583703057) (lf 7583703057)) (node (lf 52232775720983) (lf 1022395190134030348) (lf 52232775720983) (lf 52232775720983)) (node (lf 15638143161) (lf 7231790287708884205582) (lf 15638143161) (lf 15638143161))) (node (node (lf 2214797335) (lf 1144016568860000314) (lf 990910678028714046) (lf 2214797335)) (node (lf 1531963) (lf 918836584202731578) (lf 1531963) (lf 1531963)) (node (lf 140752589619360) (lf 124807187480602) (lf 140752589619360) (lf 140752589619360)) (node (lf 3326217) (lf 7305649324896429572116) (lf 3326217) (lf 3326217))) (node (node (lf 88521357615255) (lf 126450682986501) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412634141899923931268) (lf 1008923977966075980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 101161714188344) (lf 909421) (lf 909421)) (node (lf 3547567) (lf 990900779739562006) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1106053) (lf 3416479) (lf 855787294299766820) (lf 1106053)) (node (lf 1400875) (lf 1080962877219536948) (lf 1400875) (lf 1400875)) (node (lf 52232238784527) (lf 8855419057754612645974) (lf 52232238784527) (lf 52232238784527)) (node (lf 974965) (lf 6125039685380314759180) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 963869282075574277) (lf 1153049059767681072) (lf 5435957261)) (node (lf 12550824083) (lf 1135039058096914544) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603545) (lf 1022435872064864268) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711436586065756268) (lf 846767998940528654) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563942553) (lf 1026932871938015237) (lf 120959567265862) (lf 14563942553)) (node (lf 12685107381) (lf 9371873833230728282170) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280612) (lf 1022424878290599968) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293461) (lf 855787293226024980) (lf 3293461) (lf 3293461))) (node (node (lf 158331889188880) (lf 1035945571099918422) (lf 158331889188880) (lf 158331889188880)) (node (lf 127007486173379) (lf 8486529206778466173004) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941675) (lf 17181728956) (lf 1941675) (lf 1941675)) (node (lf 3178833) (lf 140750106083354) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 7305703374689027883040) (lf 548883)) (node (lf 8338730055520019054755) (lf 126458870415365) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 8412697195586731589710) (lf 14564270279) (lf 14564270279)) (node (lf 1974509) (lf 140752723689542) (lf 1974509) (lf 1974509))) (node (node (lf 5033271307) (lf 138547391594503) (lf 855787294433984550) (lf 5033271307)) (node (lf 15906152589) (lf 1080976071359070284) (lf 15906152589) (lf 15906152589)) (node (lf 12396576851988690042896) (lf 8855464095949909688410) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 1153018271025725452) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 918836587625283642) (lf 120959031279678) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 1008919578308886580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020867820241050) (lf 1022424877485293588) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 140754603163886) (lf 1153029266276384782) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 120409073901723) (lf 123159127375879) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228259873) (lf 9371927876426256826426) (lf 4228259873) (lf 4228259873)) (node (lf 131407143297191) (lf 1044959919126413348) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227941) (lf 1153049057888632852) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3178857) (lf 7969849211738563002400) (lf 1597603)) (node (lf 6912548903) (lf 1135032458745249797) (lf 6912548903) (lf 6912548903)) (node (lf 13758980235) (lf 9372026966613175435342) (lf 13758980235) (lf 13758980235)) (node (lf 1040495) (lf 17181925596) (lf 1040495) (lf 1040495))) (node (node (lf 1207006482449645572) (lf 117658348077061) (lf 103365904826416) (lf 1207006482449645572)) (node (lf 4228177935) (lf 126454441230420) (lf 4228177935) (lf 4228177935)) (node (lf 46734814781461) (lf 1144046261780856944) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 990899679556829196) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252013892092182534) (lf 1026922976333217797) (lf 17181671612) (lf 1252013892092182534)) (node (lf 104465551376534) (lf 9371927873127721943092) (lf 104465551376534) (lf 104465551376534)) (node (lf 69825364451407) (lf 1022424877619511318) (lf 69825364451407) (lf 69825364451407)) (node (lf 3187075) (lf 1153006176934510612) (lf 3187075) (lf 3187075))) (node (node (lf 14832377997) (lf 117653516222471) (lf 14832377997) (lf 14832377997)) (node (lf 8338874188302428700867) (lf 1008919579919499340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257893) (lf 1022418282294476848) (lf 15638257893) (lf 15638257893)) (node (lf 3359035) (lf 990888685111476246) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171591) (lf 3391859) (lf 1153049058693939232) (lf 1171591)) (node (lf 7046897705) (lf 1144046255808168048) (lf 7046897705) (lf 7046897705)) (node (lf 121509793800333) (lf 126458870415444) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488242360368) (lf 666609716033650700) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 711647915559436422) (lf 138549069316101) (lf 8560181059691454447664) (lf 711647915559436422)) (node (lf 1466419) (lf 125359359246436) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1022405085738827788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134155989614776) (lf 7305586271203111387150) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 3825410069) (lf 927853678659469319) (lf 1153049060707205182) (lf 3825410069)) (node (lf 11585104751532957909018) (lf 8412634134196832010298) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 811075) (lf 124804905173018) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 6494001592850987663380) (lf 3260685) (lf 3260685))) (node (node (lf 105014166282391) (lf 138546787287045) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630279) (lf 9298122895628379537484) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 140752723574840) (lf 892971) (lf 892971)) (node (lf 3162439) (lf 140747555454998) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646727) (lf 3539325) (lf 7969849213937586257956) (lf 1646727)) (node (lf 1532075) (lf 927843788423544890) (lf 1532075) (lf 1532075)) (node (lf 100949364644900102929465358) (lf 1035951073959657558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1007735) (lf 720652911562194956) (lf 1007735) (lf 1007735))) (node (node (lf 9731956877) (lf 123157383012404) (lf 140750106329144) (lf 9731956877)) (node (lf 11363716797751741530148) (lf 7600896326860307644468) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101272279) (lf 140752723214348) (lf 15101272279) (lf 15101272279)) (node (lf 1711436586065756268) (lf 846773496498749454) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 50031738707979) (lf 1080976068271767557) (lf 140752253927494) (lf 50031738707979)) (node (lf 1548469) (lf 1026922976333430842) (lf 1548469) (lf 1548469)) (node (lf 134705812644005) (lf 1022435873407041568) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227927) (lf 140750106034196) (lf 3227927) (lf 3227927))) (node (node (lf 123705863954585) (lf 1135024762768031830) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486430125394151096454) (lf 8855473095452583051340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958059) (lf 124807321092158) (lf 1958059) (lf 1958059)) (node (lf 3342673) (lf 120956614475802) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1153018272367902752) (lf 1204357)) (node (lf 10773132748219717271556) (lf 138553498574972) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638143177) (lf 1026943874168029262) (lf 15638143177) (lf 15638143177)) (node (lf 16980484301) (lf 15234482256) (lf 16980484301) (lf 16980484301))) (node (node (lf 9597722763) (lf 98966650789940) (lf 891803991053746214) (lf 9597722763)) (node (lf 1062946280492531852) (lf 963883580558852174) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1728595) (lf 9371981937213971415130) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 8560117989505461846028) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 102263507550266) (lf 972886383780364358) (lf 14161240211)) (node (lf 12416606359) (lf 981883680853753908) (lf 12416606359) (lf 12416606359)) (node (lf 123709890977997) (lf 124804502519828) (lf 123709890977997) (lf 123709890977997)) (node (lf 140204511707326) (lf 1044913185855504398) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 12684894363) (lf 1035941170838618117) (lf 12684894363) (lf 12684894363)) (node (lf 175926021652512) (lf 1135030263882940474) (lf 175926021652512) (lf 175926021652512)) (node (lf 1071983720075411622) (lf 1022418281623388198) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309863) (lf 6125039690877872898070) (lf 3309863) (lf 3309863)))) (node (node (node (lf 172037) (lf 3391851) (lf 8560172043696106668064) (lf 172037)) (node (lf 15503515811) (lf 1144039658738401380) (lf 15503515811) (lf 15503515811)) (node (lf 14698504387) (lf 1026938369496236116) (lf 14698504387) (lf 14698504387)) (node (lf 16175194319) (lf 140753059471464) (lf 16175194319) (lf 16175194319))) (node (node (lf 13758472331) (lf 119857371365381) (lf 990896383437815856) (lf 13758472331)) (node (lf 11142328850567661961230) (lf 981902377114878038) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 12544308436063486623764) (lf 9298240002412830916708) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248985305) (lf 1044912086343876620) (lf 17248985305) (lf 17248985305))) (node (node (lf 118208171548823) (lf 1080966172666970117) (lf 7969876249829001691198) (lf 118208171548823)) (node (lf 1405154423310975000) (lf 1135030263480287284) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 141302345474265) (lf 124809334931478) (lf 141302345474265) (lf 141302345474265)) (node (lf 3514795) (lf 720657309608706068) (lf 3514795) (lf 3514795))) (node (node (lf 14832607381) (lf 119852807913479) (lf 14832607381) (lf 14832607381)) (node (lf 55531042021443) (lf 9371873843126332932172) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638257865) (lf 124806381568048) (lf 15638257865) (lf 15638257865)) (node (lf 3506491) (lf 855787293360242710) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204807) (lf 3539315) (lf 6789194542823244169252) (lf 204807)) (node (lf 15637749927) (lf 1144052852877934716) (lf 15637749927) (lf 15637749927)) (node (lf 1062970472097464460) (lf 1135032458745249876) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419347121) (lf 5903633720499123699724) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 927828394254614662) (lf 139648580960263) (lf 96763332132912) (lf 927828394254614662)) (node (lf 1482931) (lf 139653010407550) (lf 1482931) (lf 1482931)) (node (lf 119311441649815) (lf 1022413881831981068) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 6493974567954688507918) (lf 1040507) (lf 1040507))) (node (node (lf 5973155865) (lf 112155823800327) (lf 972885277557784644) (lf 5973155865)) (node (lf 105016045559987) (lf 9371864826031473524794) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 140747823931418) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 792714903646765076) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031887) (lf 139646433132551) (lf 105014032031887) (lf 105014032031887)) (node (lf 56630687948871) (lf 8855419052257054507084) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 107764756996164) (lf 811051) (lf 811051)) (node (lf 3375437) (lf 1153009475872096282) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646725) (lf 3441023) (lf 8560172045895129923620) (lf 1646725)) (node (lf 11879669925) (lf 123157785854010) (lf 11879669925) (lf 11879669925)) (node (lf 113813011087502) (lf 9298185951520720978006) (lf 113813011087502) (lf 113813011087502)) (node (lf 811091) (lf 6125057699778824273932) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 1080962874132037637) (lf 8560145035292481929272) (lf 11879456909)) (node (lf 101716973740181) (lf 8486340042399976734772) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272217) (lf 1022424877082640398) (lf 15101272217) (lf 15101272217)) (node (lf 9445872513900345131228) (lf 792711606051405838) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10671579275) (lf 1144026463994478597) (lf 1044953867785797712) (lf 10671579275)) (node (lf 1564735) (lf 1144016568389894202) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 140754333990944) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195163) (lf 8560145015501272629268) (lf 3195163) (lf 3195163))) (node (node (lf 1008894837821472912) (lf 123159933149274) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1646665) (lf 9372026965513663807564) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 124807723745348) (lf 1663147) (lf 1663147)) (node (lf 3490133) (lf 140747823890458) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155655) (lf 3178841) (lf 738678305187987488) (lf 155655)) (node (lf 87650737709102135901454371) (lf 1144034160575987717) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5436416069) (lf 1135020364117213262) (lf 5436416069) (lf 5436416069)) (node (lf 7584194637) (lf 140752723673156) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646745) (lf 113258757996549) (lf 1044956070835716132) (lf 1646745)) (node (lf 12685025445) (lf 1144016570537721914) (lf 12685025445) (lf 12685025445)) (node (lf 44535523156041) (lf 9372026971011221946454) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007267) (lf 738667310071709708) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1144013269854748677) (lf 891813886658396216) (lf 1812111379)) (node (lf 103916265447573) (lf 7896125296833490157620) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696388194831515674) (lf 140754333843470) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089087) (lf 103363623239694) (lf 2089087) (lf 2089087))) (node (node (lf 12550627467) (lf 113258623828046) (lf 140753058463824) (lf 12550627467)) (node (lf 12819325087) (lf 8855401027962940342330) (lf 12819325087) (lf 12819325087)) (node (lf 65427989127207) (lf 1022424878559035428) (lf 65427989127207) (lf 65427989127207)) (node (lf 3244321) (lf 8560172037099036901396) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 3424613) (lf 1153022670414479392) (lf 1335431)) (node (lf 12148056227) (lf 139653010145287) (lf 12148056227) (lf 12148056227)) (node (lf 5167996939) (lf 8486529207877977800782) (lf 5167996939) (lf 5167996939)) (node (lf 8523751535) (lf 124809066037336) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624270987) (lf 113260301500421) (lf 140748629196838) (lf 13624270987)) (node (lf 4228259883) (lf 1080977170870698062) (lf 4228259883) (lf 4228259883)) (node (lf 6107586579) (lf 1080989269927788644) (lf 6107586579) (lf 6107586579)) (node (lf 7852433461) (lf 103363489021964) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182836929063844724740) (lf 963872583899070522) (lf 12617236560) (lf 10182836929063844724740)) (node (lf 12819259543) (lf 1144013269855010868) (lf 12819259543) (lf 12819259543)) (node (lf 139103322218701) (lf 1044916485665652756) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304358904033) (lf 140752253468686) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12684845197) (lf 1135020364117164037) (lf 12684845197) (lf 12684845197)) (node (lf 97322144410151951708749891) (lf 8855473085556978401338) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 62129454243913) (lf 124805710479398) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522863) (lf 990879889018322966) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1351813) (lf 3375473) (lf 120957017128992) (lf 1351813)) (node (lf 3825541159) (lf 1144040758115811430) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 123159932780628) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 639588118269378572) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 15033679879) (lf 990899681972748336) (lf 1171471)) (node (lf 7583703081) (lf 1135024764445753430) (lf 7583703081) (lf 7583703081)) (node (lf 52232775721043) (lf 9372081023002843512934) (lf 52232775721043) (lf 52232775721043)) (node (lf 17248887001) (lf 140746884366348) (lf 17248887001) (lf 17248887001))) (node (node (lf 7895918115861830975622) (lf 1135009369000722439) (lf 1153030369009254462) (lf 7895918115861830975622)) (node (lf 1515673) (lf 9372026952319524274228) (lf 1515673) (lf 1515673)) (node (lf 123709823844512) (lf 1022405086678351898) (lf 123709823844512) (lf 123709823844512)) (node (lf 3227913) (lf 6125057704176870785044) (lf 3227913) (lf 3227913))) (node (node (lf 990895282853200012) (lf 15033491540) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 125907840311491) (lf 1080976068271833164) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175145161) (lf 124807187726392) (lf 16175145161) (lf 16175145161)) (node (lf 3440961) (lf 140750106050582) (lf 3440961) (lf 3440961)))) (node (node (node (lf 598041) (lf 3219847) (lf 7231952429390097743908) (lf 598041)) (node (lf 15637815465) (lf 963869286907691060) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784583) (lf 1144046255204073556) (lf 52232238784583) (lf 52232238784583)) (node (lf 1153054011731837104) (lf 8559964867118130970636) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5435957263) (lf 98961684070405) (lf 1044956071641022512) (lf 5435957263)) (node (lf 1466531) (lf 1080990365010231398) (lf 1466531) (lf 1466531)) (node (lf 118761685827734) (lf 882782501033508876) (lf 118761685827734) (lf 118761685827734)) (node (lf 2056411) (lf 7231862345302922264590) (lf 2056411) (lf 2056411))) (node (node (lf 12416393365) (lf 981896874993221639) (lf 140752253911108) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 8486430117691059191866) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 59930162274341) (lf 1022413883174158368) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195157) (lf 990893083023835156) (lf 3195157) (lf 3195157))) (node (node (lf 855771900802154638) (lf 123159664713814) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 127007486189767) (lf 1080987069562355788) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941731) (lf 16846127292) (lf 1941731) (lf 1941731)) (node (lf 3440975) (lf 828746999200677914) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 747685504442744864) (lf 286731)) (node (lf 11476983971) (lf 125359358771205) (lf 11476983971) (lf 11476983971)) (node (lf 7047094345) (lf 8855401038958056620110) (lf 7047094345) (lf 7047094345)) (node (lf 16175177957) (lf 124809335324742) (lf 16175177957) (lf 16175177957))) (node (node (lf 1006739467) (lf 126452897726469) (lf 8560081975002093977638) (lf 1006739467)) (node (lf 15906349233) (lf 981896879556739148) (lf 15906349233) (lf 15906349233)) (node (lf 62127843434513) (lf 1080987070501879898) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056403) (lf 792710505600253964) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 918836583665713157) (lf 1044956072177893432) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 8855355988668131672116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510733373595) (lf 1022418280415428628) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544365527102) (lf 882783597659455502) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120407194820755) (lf 981897977524863054) (lf 140753058463838) (lf 120407194820755)) (node (lf 139650796044446) (lf 8486484160886587736122) (lf 139650796044446) (lf 139650796044446)) (node (lf 108203214782563297027211302) (lf 90168208523300) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359011) (lf 1044956069761974292) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1597579) (lf 3408231) (lf 140750106132512) (lf 1597579)) (node (lf 15369412773) (lf 1035953267681312868) (lf 15369412773) (lf 15369412773)) (node (lf 13893214411) (lf 8855473096552094679118) (lf 13893214411) (lf 13893214411)) (node (lf 7449927759) (lf 15235514462) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 10603888645) (lf 8560118009296671146032) (lf 1155085)) (node (lf 4228259855) (lf 119857371365460) (lf 4228259855) (lf 4228259855)) (node (lf 14698569923) (lf 1135033564967960678) (lf 14698569923) (lf 14698569923)) (node (lf 16980549861) (lf 1153025967607234572) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147957909) (lf 123157785034757) (lf 140751985410136) (lf 12147957909)) (node (lf 104465954128022) (lf 1008926175378751540) (lf 104465954128022) (lf 104465954128022)) (node (lf 1135030266232520908) (lf 1022407285433204758) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17248952545) (lf 6789077440436839301140) (lf 17248952545) (lf 17248952545))) (node (node (lf 12684894357) (lf 1144027564110495822) (lf 12684894357) (lf 12684894357)) (node (lf 13624729795) (lf 9372026955618059157562) (lf 13624729795) (lf 13624729795)) (node (lf 13282160193960348811304) (lf 1044959919260631078) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522869) (lf 6789194535126662774806) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3482023) (lf 1044956070567280672) (lf 188423)) (node (lf 7046766629) (lf 1135039055815114759) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386380) (lf 1135026961187029076) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510992464) (lf 6051198665889813790732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113809185431691) (lf 126454441484390) (lf 891809488611885104) (lf 113809185431691)) (node (lf 16174686377) (lf 1080983767940464730) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 1022398488668962828) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753864818904) (lf 8559955861018387841038) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 3825410071) (lf 1144016568389681159) (lf 120959030509630) (lf 3825410071)) (node (lf 32439015923739) (lf 7896125300132025040954) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214430691488) (lf 1022421579353014298) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3178765) (lf 990882087907393556) (lf 3178765) (lf 3178765))) (node (node (lf 88521357615247) (lf 126452763508820) (lf 88521357615247) (lf 88521357615247)) (node (lf 1026930679425286276) (lf 8412679180088710447180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893027) (lf 124806918438968) (lf 893027) (lf 893027)) (node (lf 3490115) (lf 120956346040342) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1187975) (lf 3441021) (lf 140750106165284) (lf 1187975)) (node (lf 483371) (lf 1135006072748081204) (lf 483371) (lf 483371)) (node (lf 52232104501263) (lf 9298140915524447191126) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 6493974566855176880140) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 981883680853491717) (lf 855787295641944120) (lf 3288604689)) (node (lf 1482805) (lf 1144046257351671920) (lf 1482805) (lf 1482805)) (node (lf 12691760790363645214744) (lf 124809334849548) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1711436586065756268) (lf 7305658328797149446158) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14564139161) (lf 1026932874152804428) (lf 1044943972181082182) (lf 14564139161)) (node (lf 1548475) (lf 963872580610719802) (lf 1548475) (lf 1548475)) (node (lf 107598382910851810972958756) (lf 882793496149786656) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326229) (lf 882808890990297108) (lf 3326229) (lf 3326229))) (node (node (lf 10805829785) (lf 1080981565829988357) (lf 10805829785) (lf 10805829785)) (node (lf 127008023044291) (lf 8855464088253328293964) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958115) (lf 17181925564) (lf 1958115) (lf 1958115)) (node (lf 3211601) (lf 990896381961420826) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 792721500716531744) (lf 548899)) (node (lf 1351717) (lf 126458870685798) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 8855419053356566134862) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 140754334302278) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812062219) (lf 139647037456389) (lf 120958896881702) (lf 1812062219)) (node (lf 15906349197) (lf 1135019266887614540) (lf 15906349197) (lf 15906349197)) (node (lf 101553901283135817486237712) (lf 9298185953719744233562) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1728691) (lf 7231952416195958210572) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 927843786745823290) (lf 140750240579646) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 8412643138097551884340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020867820175514) (lf 882786899080019988) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1153061709118554302) (lf 990900779202691086) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 8043618172539877081226) (lf 123159127842894) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825606689) (lf 1026943872825851962) (lf 3825606689) (lf 3825606689)) (node (lf 1071984270166999238) (lf 140752723410980) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3260709) (lf 6493947550754970746902) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 990896382364074016) (lf 7158066364012550996100)) (node (lf 6912532515) (lf 1135032459349426276) (lf 6912532515) (lf 6912532515)) (node (lf 13893198019) (lf 9372081009808703979598) (lf 13893198019) (lf 13893198019)) (node (lf 909391) (lf 127558583386206) (lf 909391) (lf 909391))) (node (node (lf 1207006482650996740) (lf 117658348462166) (lf 103365904941104) (lf 1207006482650996740)) (node (lf 7449600039) (lf 131951999451220) (lf 7449600039) (lf 7449600039)) (node (lf 48933972254741) (lf 1144052858850623612) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 8560172032700990390284) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777027746147745798) (lf 1026922978548154426) (lf 17181409374) (lf 10256777027746147745798)) (node (lf 1515577) (lf 1026943872423198772) (lf 1515577) (lf 1515577)) (node (lf 69825364418639) (lf 1022425977131155478) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227907) (lf 6493974571253223391252) (lf 3227907) (lf 3227907))) (node (node (lf 14832607393) (lf 117656804573268) (lf 14832607393) (lf 14832607393)) (node (lf 1613893) (lf 8486430127586663841868) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 124807187660848) (lf 16175145191) (lf 16175145191)) (node (lf 3391803) (lf 1153018271696814102) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3424627) (lf 7010510435711887654948) (lf 1237127)) (node (lf 11342766245) (lf 1144052852273938437) (lf 11342766245) (lf 11342766245)) (node (lf 1062970472097464516) (lf 131956428636244) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577312604388730732592) (lf 990873291277369356) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7600770206283894702214) (lf 138549069389948) (lf 1153030368069730352) (lf 7600770206283894702214)) (node (lf 3959857203) (lf 126458870874214) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 1022407284762116108) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753059381432) (lf 1153003977508569102) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 5972893717) (lf 927853682484691020) (lf 891820483728162884) (lf 5972893717)) (node (lf 11585104751532957843482) (lf 8486421110491804434490) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 811043) (lf 1022435873004388378) (lf 811043) (lf 811043)) (node (lf 3293453) (lf 6789194534027151147028) (lf 3293453) (lf 3293453))) (node (node (lf 105014166282383) (lf 138547391594580) (lf 105014166282383) (lf 105014166282383)) (node (lf 47834058006599) (lf 9371909871923351961676) (lf 47834058006599) (lf 47834058006599)) (node (lf 909411) (lf 140754334187576) (lf 909411) (lf 909411)) (node (lf 3227975) (lf 1153049058022850582) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187973) (lf 3359103) (lf 990896382632509476) (lf 1187973)) (node (lf 1400971) (lf 102265185271866) (lf 1400971) (lf 1400971)) (node (lf 113813078204559) (lf 1080987070233444438) (lf 113813078204559) (lf 113813078204559)) (node (lf 974947) (lf 990879888347234316) (lf 974947) (lf 974947))) (node (node (lf 10805715087) (lf 1026919680013271092) (lf 7231979461982978293816) (lf 10805715087)) (node (lf 11363716797751741530132) (lf 837768492375031860) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564384969) (lf 140754333827084) (lf 14564384969) (lf 14564384969)) (node (lf 208915598835820) (lf 7305703364793423233038) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1270046982567772170) (lf 1080976069681348684) (lf 140750776680518) (lf 1270046982567772170)) (node (lf 16980091061) (lf 1035930175722389562) (lf 16980091061) (lf 16980091061)) (node (lf 128108474179749) (lf 124809335013408) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277079) (lf 7231979442191768993812) (lf 3277079) (lf 3277079))) (node (node (lf 123705863954577) (lf 1135024762902249558) (lf 123705863954577) (lf 123705863954577)) (node (lf 8486466154191170060422) (lf 9298194953222417596492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 1022435875420307518) (lf 1859787) (lf 1859787)) (node (lf 3375445) (lf 140747823775770) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 7231952427191074488352) (lf 1335429)) (node (lf 10773348921001831055364) (lf 138553498501127) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1044953874296258756) (lf 1035951073422786638) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2072813) (lf 127558583386192) (lf 2072813) (lf 2072813))) (node (node (lf 10403029131) (lf 98966650126343) (lf 891803991993270310) (lf 10403029131)) (node (lf 1062952877965000844) (lf 981897979068366926) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 5839167571) (lf 9298239996915272777818) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 1153022669072302092) (lf 8389566549) (lf 8389566549))) (node (node (lf 7748434236364146507923) (lf 102263641767994) (lf 120959568150598) (lf 7748434236364146507923)) (node (lf 12819308711) (lf 123157382594612) (lf 12819308711) (lf 12819308711)) (node (lf 139103322218715) (lf 1022435872601735188) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249067261) (lf 140747018469390) (lf 17249067261) (lf 17249067261))) (node (node (lf 14832378011) (lf 1035941173053407310) (lf 14832378011) (lf 14832378011)) (node (lf 175926021586976) (lf 1144037463137697850) (lf 175926021586976) (lf 175926021586976)) (node (lf 1908841) (lf 124807187578918) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 6493974572352735019030) (lf 3359023) (lf 3359023)))) (node (node (node (lf 303109) (lf 3457387) (lf 1153029267484344352) (lf 303109)) (node (lf 1035920284480454790) (lf 1080990361923141637) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504331) (lf 1035945568885194836) (lf 14698504331) (lf 14698504331)) (node (lf 17114718439) (lf 5903597691702104670220) (lf 17114718439) (lf 17114718439))) (node (node (lf 13758472331) (lf 119857371717722) (lf 1153025970023153712) (lf 13758472331)) (node (lf 11142328850567661928462) (lf 123159664902230) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 102762974708232082422267924) (lf 9372026978707803340900) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17248985273) (lf 140746884251660) (lf 17248985273) (lf 17248985273))) (node (node (lf 10671546515) (lf 1080966174076698682) (lf 990899682912272446) (lf 10671546515)) (node (lf 12416622761) (lf 1144037462735044660) (lf 12416622761) (lf 12416622761)) (node (lf 123709890961569) (lf 124804636852246) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 7969714097152671875092) (lf 3547567) (lf 3547567))) (node (node (lf 14832607373) (lf 119855827861588) (lf 14832607373) (lf 14832607373)) (node (lf 55531042054213) (lf 981896874993287244) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175145189) (lf 1022435874480783408) (lf 16175145189) (lf 16175145189)) (node (lf 3522875) (lf 891816090379272214) (lf 3522875) (lf 3522875)))) (node (node (node (lf 204817) (lf 3252619) (lf 7231916400593078714404) (lf 204817)) (node (lf 11879653541) (lf 837768497341087796) (lf 11879653541) (lf 11879653541)) (node (lf 8707854107422429315212) (lf 1144039658134208596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419314353) (lf 6051207673089068548108) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1187857) (lf 139648581034110) (lf 1044931877553176624) (lf 1187857)) (node (lf 12550840499) (lf 1035953269224816740) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 1022418279878557708) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007707) (lf 7231844330904412749838) (lf 1007707) (lf 1007707))) (node (node (lf 10268893333) (lf 963882476215304197) (lf 120959433048132) (lf 10268893333)) (node (lf 105016045559963) (lf 927843783457488954) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 140752723329050) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 990888684977258516) (lf 3244303) (lf 3244303))) (node (node (lf 105014031999119) (lf 139647037456468) (lf 105014031999119) (lf 105014031999119)) (node (lf 98530627489893313900199942) (lf 9298140910026889052236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007659) (lf 124807858847814) (lf 1007659) (lf 1007659)) (node (lf 3391821) (lf 1153011674895384602) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1253521) (lf 3473791) (lf 1153029267752779812) (lf 1253521)) (node (lf 12685025451) (lf 1026922980225876026) (lf 12685025451) (lf 12685025451)) (node (lf 1071970524325265550) (lf 9371972927815693402198) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 811059) (lf 6493992581253686394892) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 1080962875541815348) (lf 1153025970560024632) (lf 11879587985)) (node (lf 103915996995749) (lf 9297996781644673400884) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008925627905540248) (lf 78071970005006) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445872513900345131196) (lf 1153018271159943182) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550660251) (lf 1144026464464650316) (lf 14764720208) (lf 12550660251)) (node (lf 516155) (lf 8043744288718243676218) (lf 516155) (lf 516155)) (node (lf 8707908163813707907236) (lf 1022408385884373028) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244315) (lf 1153025968144105492) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 1035947767908483077) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 9372081008709192351820) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 1022435875822960708) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539285) (lf 1153049058291286042) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p34868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13e463f8c5f093e1a7c71a86f10a5e21bc0df886308b61fe41db84b8a5c71a145aa86d125ae1b946eb85c70b924b6c1cb82d11b89303629985351819087e035821f1b671e4c3a24b55a5ba171c96b8b5525c6371496f82d1050e36641218db3068e47f2971c245049636cc6cc830506312d562f88b550ccd1d263a48129108a1daa5aacb55037e38d25aad2d725ba4b7c3668e2d1c46103416185b70b8e0cdc51c86d90bf6191c67b803b01da2d541e9844108ba4b8c34f83cf0de20ea44358e1710da014c3e283a102b601ac24d8bed97da1d1a971c44125c606dc6be52e3881a056c27992e189362fce4058bed90be1fc25aaccf71c461b942fd86e908b638242248bed16aa2fcc1c092d524f54b7e71185fb0092010c22d8e0919ee11244b752dd8be219823cac85f0f294b6e51d8a3d01154b5e34685f10d0a16fc33182870af928e651c8ae2a5a71b94374838e947317c434292d30da61b442e485c70cce28e451b92d725b30b4404552d789fa32a2969c5f10cc21b349698ca8a5ab46741cd52d383e61532968c16f0115304629a8c108ddb468434f85d30dd94b3e19a832d022a058c0a352cd8dce145c2f9871ca5974acc28c85ff096212bc13b92c984e600da963c17f23570dbc8d552c585da0bac93252c38f7e1f3440d52c181fe07f2401c86310051fae41087ea9077189c29986b710754afe3e687be9067213c419523b8bc648ec3dd52bd87e2165a95dc8770f6a1c2e36e870b0cf60d4a95cd1d910d14ade2f485e5071a1c72920c55324814ad635a862d0e114ace2fb86930a314ac61ee858aa55f168432852ad885e115a955c41b01154aa6374919706ce466417582ed24d11dee432877aa54f1e24911d22300d5465e37485fd04f209ec8cb44d589461352952c6130cc14a8e3138708a54320fc2f1529f8c761c5294ec61508724a02933c6e90d2e0bac17692670a354a6e2578036a5331ba4290818b0a2e14542fe869706d11cee39d886aa52f122432952518dbe10943069250a52b49942ff528b82fe4a2a948c62125214a4e13a836f2523031414f481190f22042387c6dd0e1d4a3e319870ea51b18ec38d52398dd20b9491c528b8dd20b941c38362a5131ba41c5871ca50f031c0f05285a4561e7a941c14506694a0631e85fea4ff10ec21b8036a4fb1b7437687a724f71b7435a862d0e15163e2a9858ea4f3156c32083f10b3949de2179252a4eb183437bc69f0ded49ce12e82570af920ee8d287088e831d0441d85e2a4e3178c4348879107520662ad855f047d1cf639e8818a4df1834936c5350dba49ac37688690e82204443b91c6a4d714d421486330dba19b4338870923ae140a409c86d102549a621f9267887a00da932c435086200da931c70923af475c4095261a48e21f292fc55d0abe00da92ec6b70a6e1c2292dc8710fc7213c3f152598ca2495e435886d10911cd639a875b019949568cd8846a4a71884901525190f61cec40988770e8221a437686710a05493e313924d8dba1c2a925c5590c36480a924c145065d1e9e91588768e7f1cfc3d3524790c620c2922c26f0571490e1b78360a347468c2f1524187ba163a402c833109e201291fc0fd05a5489e3889227057148f62f188172477213c41f5239870e0d8291bc0c5054148d624f84d2a46712a4918c14509d11c2636e8708a45f09bc16482b8a45b2044915c87910d148a642787a485831b74137838505821c44913c7a5109e21fa912c10d0261488e4228748a4430ba434c8119065d487e1d483f48b2301642c8823e8633011c12b820904610c3e187868b063148763b3921b90ce1e1290cc4a90a29485e08981110d31485616f8360a4270b741975211a422404412a901aa42309441299024a41f01140b3808a8b2b156c2ca85fea41b1ab4189520b80b209cc11f5209a40617fc3738196a40f096412b829aa40b481481e840720954816207840b2075480e37482750bfd480632091ff885e17fa8fec05904b6022a8fdc4330bfd47e602d84170115415682a864d209947de35683168f27219c3c951f582d607f28f9c011000a000403583df0e861f5643287d4a3e31d048f7c8690de947b613a82a103520d9a8f5c6e30c2e1abc37f51e98d3e1b7435b849f23cf173c37a88690e821ed442983530bba1a0a2e7c5cf0baa4796341835323c7215c43187b8a3c301fc27f51df8fca178c39e8840a3bb13dc27051db831e064c01b51a989521b9c8d4851b087a0fd28ecc8790f69475e39d887aa32b465428d51d587d600da8e9c14509c5474606381e4a39f204425083c10e821fdc25c51cd8dc6187c1bd86a90dfd472e2ac857aa3931dd442f875ea38f1b7431984290e1219e428151c59106470e1cf87cb8e7e1f2a8e0c4190d9d46fe37985d506a546f6115808aa3771b9c25484390a2546e637391a8a3671b748dc51af8dba46cc3a08869235e1edc39d887b23731c34387866d0b9a1bba8d7c3550ce646ba8dbc87b236b21b43db51b38dba1ed443b83550cf61c328d8c2d706a546be1ab85d50ddd46b636e881110261d0439d886910f61bb42e68708a35709d41b251a98872469e254851aa34b178c43d91a390da20f28d0c6df0942140a8cfc3a908261aac1e7519d8f86466e43c8876a333146434b8366a32f14648cac4af096200da8c9c3af07f546463128629184d) (ReplayFast.packedGroup 6 0x4214362833920d5086643b86ad120608643ad82369c2f240c3adc2d7128a1b66021804704ea1b6210cc077003601b410c83bd877a283c06c43bd877a010c0238e4101d23b6a1dec043008e385a10cc8770d5a240c4eb80490af628dc44a8043007208643ad8e2305e6048c24583c1077a12dc2b280190e6e217c3a980b51cc73a743628ec0891701dc021801b00da012433085f30c7a26a406c845b1e1e122c4bd4e23808a012472c80e91d611d6e021804901c6038473985651cf108de71180490af628dc43b8dd71e9a1ab44eb869b03fe1d6c7318dd7148621dc356890313ae01242bd8a37112a00e474b8125024601ac3a1874510ca219c39987510162010c01c804700923a0c73e83bd046e006274bc077008a006c03680471d9625cc06c84790cc1398e74282f79206086444a80430072012417b82f3024a048c03587430e8a219443387330ee21d4400c80b1077a3aac74b8321026a398a7b7c0470092416483e858920f53ac679d85651e853a161be8383251a29623adce23009215ec51b88771bae3d34356890313ae1a6c0ff88d70eb60f6c1be837f258e25123adca43112a010c01c806d0042011c03e8747019a118c1fa8973024a01ac3a288670ea202c47448e850b1239f21edca43112a010c01c806d0042012403e821905ee0494091806b0e861d1443288670eb61ccc3a880cd003202c423183db077a0fd475842f7912a011401c80491cb202c43a888670e8a01ac19d82f71ede15947b942f786de0bdc4a287a925cb1b8413788790f6a0d4a96ec043008e198c907c5f5053939660228043009239642b28e529e9b290c4eb8f478092168c1df916a9c47375c036801f00f608fa70bc0e301c239aa3a3c045008600e402380490ebe1d6c42f88650e8e1d3c03581251c9e3d2c1e080b29c13011c02485a3077e41f26ebc6390cc1366631c859890ef07fc43b929f14b135f61be833707120d0c4a289030dc209bc16b839906a634ae8ec87c290ef21dc606c9a9141f18f4330487790ee14dc50e89f513b713d436748778dba1b4419b8383251e21dc43c87c30cd60b0c1cd4973808a011c7a88f4d0b123d1a2bdc5590af51bd636e826d04ea25141c2871105ae21ec8da83528af71aac2df857a8db30dbc15041ff83fe1b6402180490bf6116c51c897a8db307fc021804925ba16dc2cf8a0f0dca1b642fd86e90c121a7422d86f5147225cc488897f870249f237ac69d0c1215444bf89db07821bd4987856a97db213c4144a399c4638242248cf68e6b013439a458b8c5a162a405c85f0e8e01aa3c6c7f503da1f043c6469189322fb403541ff981a1a1451c92dd0b9217c43338a0f26124c542db86471c4635f440586cd241e022c27c816502d234ac9728e17080200f46a2804f1bae056471180f10be2199c34881ff2636366412682f31b6701ac6d9821ca6370a1c6f753138ada1bbc987c82710c621ba972c3f7006a1a46348823f0661483e6eb81591c4603c407e80f919ee341c047804d019a38b63ad88650f0607b2405ce230d0a4c546be80f10da638b4206815b09321fc43f687ef10be2194433880b0eb61d4427984f1098a4b941fb83a91c1201041e084b71a5638d490781bb01f233dc683808f01654b9670b8053099e35140b1808b01fa03e467b8d07011e0332606c68514724b742e485f10cce4c2498a85b70c8e118c7118d7d01e230343698e2d081a056c97283f9261e385c07c80530116483c0b18d2b26263512972ce231c5a1034231868f098a13c4405885f0fe2126c972930f09ca03e498cc16301154b9690f8e09089233dc71a81bf1bdd303671192e509f2022c07c8c0ca5cb4b94711531789ba079a978d2f109e14c5696b8c150da54c4e08284cf09e204dc988c807261b21943b8530b89fa022a60ac16b18294c262f885fb00aa016c23f93090d9a4c2c987930c90ab21b442a8682a61f388c70b84691a0d4c36347805700b613944c68e2d099e385a985c0571a894c2602c80570d220cc23a4c74900d54c1e0f692efa5de1dd2982d305025220243b3c8670ecd4c1620484f2a60701ac0589301a5c61d1297fc105026d4bf697e8c250a6231ea97ec5330a6a302a635cc130a6e31aa90dd21b0ea14bee57483dd15514be643192f790ae1a0a97ac85f10154bce432875aa5e3202c977c85f0f0d30469778c1118dd4bbe299853718314bb629b854d1845201635c84d3100a162a975c0c508b54b9e3f792e390ce1d4296fc14506614b5e0b68c1581fe022a5aac5bf0cc128e62f88a2f8b8e1982507cdef0d0a2d543698a0f145e05b46be4a2f941e1a145aa86d10b8e172496b8d7d0bf617c43338e2325be03fc04591f900aa385c23f8d0708d2266a507c68516aa1b442db85c70b921b4c96b85f10c8e28e497386671c464b7c0788a2f09ea283c509808b1c6a03e49718c0d9a0e11b471d4a2fa5be17ec2f88c0d011647e402a8a2f13d2385c23f83dd1335303671186e70bf617c407c8d071c7612042368c0d18294ba63a888670ee54b9e3428b550da216dc2e386d325ae191c03c807109fa13e40b48d2b007a388c0788e3525c64b9623183f91c76119c70b52e39c461b9c2fd852f035611040df8d6119ee116c04883cf01660ea43a88e1710ce10043f7849694731a145aa86d309d64b5c51c86e70dca1b642fd92e309fa)) (q (ReplayFast.packedGroup 6 0x1692138c9d7012a1b0c34582c3009215ec51b86a505de07fc74285b71486167c3ad897b078209c217bc2f7009215ec51b83d90ad2159c02180470dea161a3e3c5f50ccd1bd63a381ff1d0a02542db8a430c6201ec036801f047e01242bd8a370aa2010c32c86f5003a0b5417289450dc209bc1a987bb109e20fc38bc5e30842116c2ff897b04fe111c2218ea28deb0f6c4818a430aa21b343e3871714b21b7435a86f505aa1a5c18e82e509c625144eb89f504de0d4c24f87508deb1c5c52c88d714861ad436e80c70c6201ec036801f047e008403e928313ea0fdc41e85fd08fe4bb437a483d8bfe1084963894504de0b5c91d83528f8f0f6c48185510ee2235a3a3c1ff1d0a01ec03680950b6e007c11f8a43009215ec51b855100861a2c35686c313ae240c19683c10e8e25ea17bc043008e161c024857b146e0f643e385690ace07fc74280950b6e290c318807b00da007c11f85510586196441882f7003b0f6c48186d3003a0cb2418c2d505ca25143d1c6e104de0d4c15e92290f750bde1ed89031486167c2a8806d004201f436688d70ee21c5c52c82f70d2e0c7417284e3128a27d41fb826f0f450bde38b8a5900f601b400f823f1486008403e928313ea0fdc17b87a38d6a1b7431882bd0f461e84431886d106220f495885e31352108423d477186361dc424e869890af0f044eb47c7809215ec51b8569012a1a2c35686c313ae1e7e1e0897b0eb7240c0ff8e8500f601b404a85b7003e08fc52180490af628dc2a88043065a1d1e22d8433140612843cf43d983fe3a1403d806d012a16dc00f823f148601242bd8a37004201f41ec87470eb6199c84d863d055a26a41fa90c308d243023adc2c307b61d6c35289028eb7167c2a8804500920f6c481821b00f2215c79d8d6f206235f410c82f1063629643e386990d6a218c24e92f680f30f6c481804500921b4c03c8f7705e643da03cc9030aa2010c024801d05aa0b944a286e104de0d4c3da8879104615ac305897b08b610cc50188d713ae12843ad401d80f2007403686990662127426d8771028d215e1ed88950d9a21dc18d88570d3121de0718045008600e4024913b1eee3aac89e8153011e02c420680ca90af1274481879f91ae1dc61c3875b04de25123adc387071a251452c86e105ae1ad48f24751a3c61a0a3a3c0c700f601b404a85b7003e08fc34586c3065a0cc42d2863d0b451696521806d0042012403e89a907ea235c0a2838d13ea296429b83dd22b1168e46b806d004201f40a283f709050f661ec89d687b7011402383da87b307fc74280950b6e290c2cf80490af628dc35185a307b2010c0238587a41e199a1ecc045008e0f6448183db85ba0f6a1ecc0770586290c318806d0086006c024821b0b0e25ec1ec845b1dbe10bc06c43d99486225403b8045008600e400d806d0042012403e897b08b610bc4d483f501b23c347668e4307b2054c07483bc8b0f1a8c2a8860b0ad6208c43c879f0b0d168e2cf80490d5a1b0c48185a304e20e5c88245a3808a012479d82f3203d09c62a880770086006c03680490b461e7c43c88230ad6182c4bd845b085e09c22d1c6310b0f0bdc15e44b5808a010c023829d04da09d44a286e106a60b5416b890307b70d0c18a427181b23c5211bc2431b5d032e980806a812b07fc024857b146e21dc34d86ad13ae375c11b80950196240c13884b51d0a0f6a25ac043008e039c0708e8687b701ec036801f047e290c704802100fa0f6c1e084b512e6283c1fa44b5824a048c44a803900d61d0c43287710086011c1de88d7026a3a040ea8e5e87b701ec036801f047e290c704889500860084023804900fa3a0c7b7808f07ea1d1c23180cc84e3375c024857b146e21dc4eb81ff0d361ab411b80950196010c0248e8504e20f041dfc97b143a14a423043bd80d64c0405b427180ee006c036804700923b9c13890708197290c48192dd05863a1431882f7077a235c1df80cb05ae25141c392c6877f032460643bd83d601dc022801b00da0af43cf88790f8608641de85651efa09c476743bd80ee011400d806d00923b341388f7685ef010c023826d04de0d4415040cb920607ac521863101960bdc7a383da85ef0bdc2d183bf00ee006c036804922823c4c138c1d701a9032e96e82c3019609c415e879f0f4221e443687c3107a169410cc2f30731025643b86ad120602541de875b04310ef603b801b00da0ef210cc2370432032c11b821904e2375c521863100f601b400f823f012a01242bd8a3710ee3d34356890313ae1a6c2a88895008600e402381ff1d2e0494742806b0e8a4b7443382c30ea20af43d1886310ae122c1e084b5016e3a2473e8cd90b0e1a0a245c047009241fa04ac237043201242bd8a3710ee375c7a68a430d5a240c02181ff1c2e4b7416186311d0a09c406582bd0f3e1e8443c886d0f861edc41e85a505e60e6404a848b01e203a42b28ebc812b1ab448185a513ae04941798895008600e4035874510ce1d4404a83c1096e159405b8e62812b010c024809519ce3a841a9835186de251204ac5510072012404a8091016e0d4430589450bc60dbc6ee45a58aa2011472c80950b4a15942b38d270bc516962a880450092345c7c385630bc5032e0658c0c846f375c52188770d5a240c4eb80490af628dc02280470b4a086c7a8907d096e) (q (ReplayFast.packedGroup 6 0x145a28ac6e70a290da637483688a371b9c28d45138dce144a28cc6e70a311c063718700842b157c10a43b58aba0ed206cc05501b1037602a80dc8b3b156c2ce414780ae051a06dc05501b5035602a80d481af015406b4131808a04c22bec5590af916062ac85808b37156c2cd45998ab616622cbc55b0b2d08c60238230879b01241e643cb80920f2a1e8c04907a10f3e02483ce87a701241e943618dd20d821b1c6e906c50d96374836486cf1ba41b3457f8ab215fa2c1c5590b051c1637187048e071b8c38146ff8dc61bfa37ec6e30df923de36d88f6912b1b6c44a4747808e1d1a2bdc60f0af535be37392b29033016440c4d278092467a399c7330031345e06a80a519cf029c2ff4cd987ee15741d8869899031a6408f8a2c981b17e413d82790d3228ee25584ad006d28b62fc8a2c945f37dc6f88d1300f3055c0208078945b17dc056925e93eb40bc87a8397217126a688f8589212d1636316858c92e70ebc1fa49378d0e1b3a47bc6df0dc22e4a470c6ab0b7e1b3a44ac6df0dba328a43bc63d0ab616dc95e4831906221ae02d84e690af157c2fc8231053920fe16883d8907b1ad435b8c808ee30d1c3b84837984614dc63c483189ce138c1d883f49053308c29a8c908fd31edc2a747bf8876034c05647b789f64c2a3dac16502c61b4a3d2c63d0f3f10bc2404771868a022a3adc5c9068a1b423a3c073004e08c238bc05700b20cd209dc34702760cba37ac63d145d0e6636d8398896b1b6c25a46ef8d3a18242d2c6db23dd159e34e860906a31b6c37742f78ab60bda01cd06f1eea0bcc87a401d803a01242bd81ff0db200e411a85670b4900e600e86d9007201242bd81ff0dea4a3438b894d06fe0d4451d4717870637e237ac0390bf2011c02186d9003a0a7416186a10db601242bd804506fa34a46cb82f307361f14436886b0f6e1bbc2b48609126d1bc621491a08cb3010c02382a080730074024857b03fe00e432c86d9046a159a361c6090d3a49f22b3c3830db623dc47086090d3a159a32cc2350b4b2424946838d1139168e31e8482873b46741ce45878db61bc22b4c26f23610bde2db8d988073007436d80490af600e417b86d90b0e24dc1c185688b0f07ac00e86090d421b6c02180470706110c377886910d621e443687b50f8a0e7c161829d012a09b48d8893885ef07fc94f80490af60bdc51d43db84fe17fa01cc01d0db601242bd81ff00720f6c51d83830ad21b6449b45698c6a01242bd826f05ae0d4c3dd87bf109e1f343d2888324f628b42db8d99012a111e11982c305710f6e946838d11950f6631e8666812b16dc31c86628073007404a82f7070618242a886a10db601140218039008e01243238443201241fc7a98e8b0dde054c074887110d6213c43688290f8a15b42cf840b25ba0b0c1cd83390b5e20dc41c885f103e1d4c3a580b1000a01aa17bc1ff003a1b6417b928d07b50bde1be801d012a1b641a886090aa21a8436d82f70b3e4c4a17bc63b0cc1025600e81ff05ee4a3430486a10db6111c1ec80950b6e291c49c83830acf18d413784b58dde48ac95d4095809202541c184b4812b4a3404a44b5a2aa15948a1448b909e1fa2223d28d0c121a841ec83db08870e0c93e43db929a0dfc1a843d985ca09d492143bf8a661c2217bc01d0c121a8436d837d05ee16dc1ec86d9077e24e21ecc37d003a182435081ff24fa1b6494f83518c121a8436d83bf12990bde00e83510aca4b74161837d0c12011435086db05ee3e521dfc26f05ae0d4c1ccd1f10f690d4696e82c306fa182402280490d421b6c7c482f78dde0bcc10cc8750f960e6a04acdd7148d01e625b930480db136434c401d803a02542db8a43009215ec51b81ff1d0a08d448186310bee17e42cf8043008e0124150845b12f60d4430586a50aa21b8413782d706a61ed43dd8879109e208c41f856b0bc6111c2218cea803b007403680490af628dc04a859f0aa207fc742823512061a9436c89450dc209bc16b83530f6a21e4411856d0c1625ec0248043008e116c23085fd036e0a82036c235009215ec51b89030d4a07fc7428095003a167c2a88043008e1b644a286e104de0b5c1a987b510f2208c036829d054617f40db845f12f6182c42b856a80db07fc74289450dc209bc48182d706a61eec427883f0f4a1ed443c87c3009215ec51b821b0d4a02542db8a430c6201ec036801f047e00740f5859f0aa2010c161865904320af41cc833706760bdc03c85670e2d0bde0ff8e85128a1b84137890305ae0d4c3da8879104601242bd8a370d4a02542cf8551112a011402180390d821d1c2b58f831ca63e04305840d01c20ef200ec01d04e3240c11ac6ad07b50076024857b146e0bdc35281ff1d0a011c00e823504e241941cb900884e3010c023829d096a09d43da894510f20b5c3d482f4846b01242bd8a370d4a0bbc04a868b0d86275c3cf80470092401482f839720cd0076024857b146e1a940ff8e8505ee01ec03680950b6e007c11f8a4300860b0c138801d09161bd430583be803b1a943188551112a01140218039008e20c400e86cd07b2235c3b890571e92400c740907520e608d40a980e9081211241de43d980ee006c0368047009241c4773877101a909c604a8659009215ec51b86a500f601b42db801f047e1a2c3618331065a09c406387470b46) (ReplayFast.packedGroup 6 0x14a489d53578952138a9aac4a3093e313a3a8c7510ad14d4e987856aa6a319ec1a952eb8c7a10bc240861301f211ec02d933525d54d3e0848134a69b03940719016a697025c0664edd81e2039c76e5349881a101c86253478c6a09bc25a53458c7a12029a1c40d1c3d4b4e364866490b303e496988588b631d1441c85b0a68301fc06a533f9476138a99ec6b524f649842c5533b8d2e138a99cc26f0579219e2098866a66f080410e52eb8ee2104c97553358092010c22d53018dd24c02999c27506c94cc607b80daa65f1904996c23d0b394cae09393298ece1dca993c2f31ce14c961279222a647182c950532180fe0b4a98fc42508a14c4698884eea63b1aa4367531b8c3e0dc437f53158c1a1bca989c115028d4c2e1a192eca61309d41b78360a367220443991b2a60b187c37f530185ca1a6295ec6ad2579218631a8860a5ff19041f88596a5ef17841ad52ed85ba483296ec73d10e64b3e34f8586a5971ac437f52c785ce08fa95ec3430da54aee16e834306214ace3598698a56303a405b450589421412950c3c10ae54a7e1178316a52708bc42f436386da0d8a947c25f05a54a3693f85fe9eef1acc7bb5273885e46563209194a4bb18345f35243813a00da91dc60d1d9548de117857c86c70b7c1b1522b8c6e1d02913c6a10b0d4896405875ea43f17f414f5219845e209290ac2df0625400e1b79002a41f0a4c2ff51f1845e47be30d8582a3db116422e83eb07ca479e30c83cea3cb1a7c766922d10c9478e2e98350a38f062c95451bf886644ea8d8c61f06f61c128d6c49f097146ae21985230a3146a616f8698a34f14b4382519f844e0a6a8cec4a1212d46660b5808a9d5710cc755519587e211ea8c9c6410d120fc42cb86c109c143de35090f6a2ab16d43675141875a0f2a89ec63f0e2944ee31080c508b943de8d685030ba617641a887a70e11430635392f8a12f1a7c37691ad0a0621ec84b509ba336140c84bc5d90e1142163d38350a0ff1ff4439507d87520fca83dc35125720d527a4c7e30ff5149e2938f48a0eb18fc20a841d0b2d41c6304926ca0cf14ac37e505f9026140a82cc6170d5e1bf282bc6190792472a743c3c11d0d40c605180d49d831aa4760501f84d2172a801c27506cd3e1e1b683669f07134c40188149f03092440540dd8146037260ac60b18293a1e74388649efb149c2a54f77845e0c427b9c87b102621927b7c5290a9d1bb6409873b0dd93d4e01780d49ea304147a6c137261a1ce2380c52b0e013d2630e86fc9e8f028c06b4f3b8bd61bf2789c42f08f53b9e2b58edf89723b6e3fe882a9d9f149437e4ecd8c1a0d42751c4391d453b2e91683509d83187429686fc9d7b128c758c4250a053aae28e85129d4714842894ea190e20d4274bc2670b953a2621485029d0f12e43fc88149a2f12a42894c15878215aa43cc6430e291f9e3f3880309a521b607c80da88fb17cc23e486787520fda432c42523410ef601d83bc90c71b9c965483b8dba20ea430c6dd244d217e37491ec90bb1b6c8f3485b8db646fa42cc0551a2d215e2ac8856900b154c40248538e2e4b3a376c6db0dd9174637391948b9f17442e7484f8d724ac2160c6350581213602d91a8908b1ba48cc48438a6a471a2c6c5530b1915a637085689083013c97f458b8aa6162a416c26518292096310923686af1b841ab456b8aa215aa093c03d024d088e01f8222844300fc110421d807e08721e1c041078502d601d80b4816300ec05840b3807602ca05bc03b016d04de02781368273013c09c4135809e04d2066c04d019908e60288238825700f409543c580820f12112c03f044904a601e812887c3014c1f043df80a60f7a1f1c05307c51c3636e870c8fbf21b43ef482190da20923c7c8790f1d1d2e43c874a900321e441647f390f2200200cc84500311f4642287d08f2f21143cb4755908a1d523b0c8450ec11f6642287f28faf21143ec473790be1cda3bac85f0ee91da642f87688f9b217c3eb47af8f9a1eba1d3c821074d1ff641087fc8fcb20843f24827909e4a82103c84f040d207e427884c8f57218c3d547f990c61fe23e9c863104d1f063e087d2901f1f0440747f58f821fd23edc7c10fb51aee40f86ba9073207c41c479d903e1e723ccc81f0f311df6433877c8e672194399481d90ca20723cdc8650f351aee43086ba8d07217434147cf90b61a0a3c8c8590d051e3e42986828bc7210c2f1474d9082178a1d3c7cf074d081e3c882068e971e3c103406b8e9a01aa3a2c74b00d51d0e3a2806a8e731d0c03540198e72006239bc73700313a161e0860b0d46114405782a11d07085c2b94e818dba4a3a1a9c6e106a50d6e370835a86ab1b841aa43598dc20d62379c6db0de51c4636e87108a131b7c28445038dbe140a282c6df0a09141e36f85068adb15442b645718aa215c22b7c5510add15ce2a8857292e7016c4b9483f8c2a20fa6ccc55b1b3139f630983d89cf3188494941ff8dc607fa739c6e92355398e37492c69cbf1b949464e598dca4a7a2c8c2590b21390e2ac92729c8301149124e2380b6487a70bc63324b9382637391a69bbb1b9c90c4daf8dd2485211fc059047d0fde02d83f687f7016c1fd43f580b60fd21f9c05b07e50fe602d83f89afb016c8c947198dca1c6238dc6e50e351c5637287148e3b1b9438e45178dce)))) (q (q (ReplayFast.packedGroup 6 0x365608f925e9b0b527c70284071c3d08dea5182371b29087ea4a8deb1b0a34446ed8d9f1bc2528ca4f81530aca014410080f1043d52ce0ad81531a3d52c62fc86590d261a542ac868700b20c6492f83130646047a699d4951bd636dc6e38d4d1a22376c12980ef28ca054c083840b05de049c3b5922300a2013c6cf83231a6552be07a809d01a952b607494ab812202c2a54c5590abe4d8aa53c0f301ca3402a52cd1105e63612a51c24f049235faa50c041007e361aa4fc40f081637f2a4ec2011b65526e07480f119d5526640587430ea64e463b39390a92f11541e85495807a010468a4de981f20b4a617c55b1bd636dc6f48ddf0c9a30baa49c30928c9524604e80d8a91f1ddc09b4c2f88ce1624617548d820e01e26e0ce1b0c9a3702a45c0e9012202c490dd21b03d951962ac855f28c91ea68ec87a8a913373c6e4844919bd521e2b28d6ca90b053409b548380a6013c69b548181a21202a3fc5590abe098c1184ee78c160f04773547d85a2199aa3dc5590aba0f3aa3cc5590ab6407c74b9460907320e43a254778b4238f2a2dc04528b551d62ac855b18be319c2d08c6286ab21ec8da8354a8e715642ad807500e6172aa38c1d3065d51be6c185651b9151b66bb8dd3072e3702a35c23f066151a629b8aa0a8cf064c0c7925ea8cb09841184c6b8e0e4bf463554639ad2358c1798d08a8c335ec6ea83971b85517e7088e27099e34faa2ec259047d516e087809f24bd51662ac855b010e02142e5545786fa1c72a2ac37b0d5f1abc38254538312061401b54518c861c7291bc6b3246d513e055811b032d51162998b80a6234c4409b4329809e0ca476b48f9863223ae30d91ca86530ca435680511de60c8c781832900a63c647208ed111d63c8469386ab0d823c5418c88f91e5523ae7208ed100a23bcc1918f03065223ac25b94451e2923ae0288ef311d60bcc77586ab0631511619480531a4e3c62683c3a9079d23e677582f30aca23e2194c0511de6014c78c8d07288a137420a805706520c8c368859319b1513621c8480a89718f416954499dfe0e5c78154478f0a1d9c093544580a23bcc19186d2a887164c3674e4182be3902845c2b521150d86175827906c1510630c83c70b0550fe31082a0a87b1afc34c52a98316148c954543b80ae01540f45437832a499ca1b54398866147428b5437832a50d41b452678d2e499aa1ac5fd04f209ec2e8543382e250c62518508a85f0e2438e456b878215aa84bc4a10a6a425aa16c4330a2550ae0188230a6371aa498d523b8c7216dc3304ebd8a121cf44408e168cd748ec75e46698cd61794334484f8aa6213aa14c161028d509e9168506a84b0d44a11d22d1d1140ce80b903307224082933c51b087e499aa10c4a909c1507e1f884e0877f1adc1df52018ab64802a0ec23f0659506e0a284e6a83349342ed8352a82f0b941b054158bba0d3c42a4dd78b66375aa09d14107960ea427054118d9e16d42e186d310f21c641908830a81f2fb440b456b8ad6112ca06c7e5105547061e9841b2381502e20d83d2a813189c9b6c38126d9501e2da86d4a80b0f7470b853710fe122c23854039a560e6aa00c6e527ff0b7434c53fd884a20ea9fdd19b24994fe6171812d06254fde151829f044e09dc01b53f58b4215aa90cc27524314fce1a19212a7e349543844e83876e3a0a9f7c16909fd46ae25491aaa46f186c91b53ed871a051a9f5c5c9003a022a9f4c11702321b0434c53e785e608729f2c119022e1a629f1c1d301a94f5e9eb8738a7c3059426e8146a7bf17942f9845a88c316742e5445988c217ac22c478d81e21e3424a53dd85d609e41b353db8c3615f29ecc0e90076054c095876b0eaa488c00280b2a3ff0f3c1e5861923fd4f5e9868134a7ab17b42fe845ca7a70c2409847db8d66160a241c7db0ef111f623e8482a7a318fc38e53cf8112020c32382d2a79b0f0c3e0c7c10eb14f2e86b846f1dfd4f2616990e0a78f0b4c9e2c089010a13fa990c08526414f0e3ae93c1a5c602c29dfc2d304ca099c36b53bd84ca0b4a8dfc523237d4eee20b83f88f3f190c3cf53b98bca17cc22e53b7820e1d3a9dac1b30539470e326918e90a3470c42853b3812e1cd29d8c25f05414ebe0de81bb05414d863029360a75b101440553ab81120b4a9d4c605274f1a841a853a585ba0cb29d1c5eb0bfa0a6a9d0c61f0d631ac4382539f849a00fc027814f24454e760ab81052737133c09b53998c42117a9cbc3d3079613fc01485c50f6d1e464198790a72b046c34c5393841a08c29c8c127001a02c29c7c6ab0af94e3618e8698a7170ca434c47578f321d5a9c4c795270f1d4c05853858aee0f3a9c1c10702514e0605280d8a6ff1dcc9bec76702514dee00680b2a6f304140948765261a21023b6c7990ed94dde1d488670b6a0f3a3bdc08f0ef54dd630d85ff050615f2994c127265204da3bdc0cd0ef61d729b9c10902f204dc3ba877e8ef74b8c059474f812202c40bc877b0e9d035e04e80f501ad1c2e8cd91d90e154dc63e287c3236a466c385536f8d2a0cc29b6c6e126d6209c3dd887f0e154dae33b867f26d349349b3d1b706a54d9621c851aa3ab28ec99f84e1028247529b1c25f04614d8692c8350a6bf03fc8fa52ab80924aaa9aec40d01e21a42975c57707a54b4e31e861325d64b4a9adc42f26b3) (ReplayFast.packedGroup 6 0x55061bc9540817f10d405f54e582be5392a6cc41b29b10c2e20c830aa66f090c99b4d958bce36529e9c16727a555ee1a193a4909f18bc4274dd78c1e375a9a6c0e726993b760798edc8b1b1ad42c64841829621022c5c6b50b15149e3958526865301341944d078826341aa48c0f5292155e61c69450aaef1064a3d51f18d6647c283ec41320f907fe2f481fe9c47104c71151a58aa6469493d5571823a02ac0cb556d859255a2aa5c2c904324ea2a2ac2e32a954b1693292c503060d9a22fc60108be315c30186070c0a314c5e08c59259314b4a2a49c382e2400a22fc9c316e60dbc13a92391561061606285590866218c22f85ff030a06241e392c8aad30dfca0194ca938755b4ab889c3163e0b5caa2956918b555d61bd87029387271c4e1837527420c5c62c860918a555c6ab6837f0baa14b462c957106ea2c7c16b86a106a655ce95f88750b0d55c6ab6852d18b2182462985d5138e270c18b8b1f05ae1a842c3956910d2316c8ec863b28ae0d4aab7c1f103de022aa20d1d906a517062e09056862f1acc1178825288209dc139803705c604b418b556d978218343058c5918a60dec39491eaaad710cc2918516a5970ddc96555698702173430085d506a655843dd86b52452315417b8233057255741618c590e520252ab3d4ff0b2d5596394931aaac74b0c1ac55618b9a17549b4555d8c6a0e0c137870b10d25574aafc66d0b0d55761c1863504de1c2c434856718a6493443d91b529960d4c58f867306a2181462b95238b7e48da968c26525a11f061e59523079d0f160768449078a1f0405b555b809e0544405544b8112020ca25538181f2339e06c938119cd55662c983f4aaaf13d427352eb88364baaaaac5770461554e30a8664aaa303e4818554fa5c65492aa6c5e50bea0a6a054c0ab015217fa721ce43047d552e1708036aa9318f421786130bfd551e3068425089555163918e58a3531ba48d4554385c20b8c93f55418a5a1ac2901d003240654fe0c3818324bd54f6211844aaa77495c329553985921942293c6a90a4d54de34486d2aa6b2b24555853115a554ce31582bc8ceb19dc33a85e28d5f154c31287408c2f185c357553191061c3aa97c2290429479e8f3845caa5b21c45f68572a7eb180c9fa552b81ee3d1aa94c68b065d02fe05f94e784ee02b29bfc10526fd538620383a508ce539a3e6d4e108ce1f3214ac3cb29fe0eac23d4283852a0a0aa93d2e329c516b641c85aca72b0fcca6d83f6823b04749ca5525811e038405955238c3215f2a90c3a529f5547e23394faaa3b01042039222aa3710540455519807603c40a6804f2a2f1d0ca8ad2e32959544e3629216a437486c05955118f0a07b2a87d223101a13c2a86c7d507c5542e22080b2aa13488c3c481ec85471af49f240cb812203b406594d085330a642f682a285070a0c2ff54cd82da53329bec2e90d3113be277937d1011511ea2381ecaa0f106c1e75505882e0fdaa81c8eb0461540604780b0a5670b7495954ff8752104c1e554fd883213faa68c0ed29a1538e04880b28f9b1fc43f787cd25c6538ca7dc40107bd53e60a69307026d53de0b6949f81ee07f29bfc14b26fe527aa7ac0e1089253ce236877aa9e3073498954ef811e038406654eda7ca051aa75c3270d31397e3918e5ea9d310541f954e789a20f7aa72c10d03be051a46fc31b0d311d8e13191f880cf1d8c97987f50f06125403381ec91b7237c46d808aa9c7004405953ad80a64eb2a70c40108ce12529c8d2e32721537e1d583cc861711541e542fd82620bf41858698a9bb0ea443383f329b719042cc538382a64e0aa6cc5770799535e23680cca70b106c9c24749807a1d22a6ac03d02ae10343a454d383ba40c2a68c449016551f630a947ca99f059498954cd808603ec04554cb86fe15a29d0c37727411d5e1d683d088f3183c507447788ee11e42ff40b5816a1d5c99b54c9820e0bcc09345758aea0c623cec051080a16243a2879d0471531e01a8031079e021c09854c5810602041e794c3806a08c2a60c03f02a2013c2089324a97f053408494bda60e04d28f0c08323c10886121820104414de60a5937880071f5c911800307bd52de0f6921d025152c611f802d01b152962678d409b8f481c11f4db79b6e0e5c6e34d9f8146497a6cac5f929791d1e1a19464843f52dc30f868706f61bfc38f87290e5617e432c87050ab2157429683d10e8e087c15094a904be4c2c0d28309025a37a45168d3380ae01649b74a2f80de0b4a10fc5590aba0f443a385f90cb21a4c34a8687035202ec0dd828920060c5c10f8d3311ea497c081811f1b2a1b2c1908afb167e0e045174d9580ae497c34a832d027e0e3a699c6870d2a0c5c2fc86590d26016492f811f027e29a210fc2890bf219643498695185e1b2410f805906463652617d4a51b8d087e144821e8e8f17e432c85ef0bee1a4c34a85590abe1a1c14f829b035202ec0dd94b11a665194a3f82310e8e1b54044808524be13fc08f84dd08f6367c6178de09a671a543438313066e1b2469954b78c3e1a1c1bd87050bf252dc0da829f296e03fc30f837b0d0e1c1437f8729297e17e40da82a104560b4aa5fc5f9036a52f615094a9053d52ee3268d72a97334240ab8d74a96f0dec6b554b5889203b405b54a38296527e0828134a92b1a540eb81d30669)) (q (ReplayFast.packedGroup 6 0x14c437856498846209ab23c637104d59160c092cc8d774d2c0ac86baac87016402d859cac8317f414e563f811208fab12c86f0b0d57d625095f4ac3f0dbcb0f50bdac4a42f2973d2e7092956161b79584ac7b219c23d5639841208fab16c36d2b095656a0195948aff186c2bf562b8a42062c6ee561f8a4256f60c595bca4370244074921aa06f0e441cb9036a6574cac09a55cf820e049aa23c10702a6511a90ed21d03d9505e01e8041098114ee29d881d0fd91e2e1c494168b9f1cbc2e746bb881e48922e7c7250e5658e4b1685cf2c3d178e13382d28b9f58f425095cf0e4a58ac39585e316921a9cb1c962d14ae296c9ad8c37085218a416b837f2ada532c19c833b0f764764914848b103e1f0c99c839f01c607b43c3878b1016123432986550b9e169c20286bb0a6211c2b1ec725059258e22f1c7252c7258b439585e32c3f1cfc65155c5909e5714328473f88664d622f1c7252c7258b4395961f14ba2964ae7962b06ea0c5c66085510c0612849ad8c37085218a4370837f04de1d342f1874115e21cf439f884703264ce4329817108da1422b0fc5290586587ab02c5532c0958e63958cc8ac5b1cacb1695cf0e4a58ac5a4963917fd58ee21c85168f5b1ff43d656398c0e295c52d837f059218acab694cb06720cec3dd91d92452207c3e193390ca60e7c073963789225422b17c4892a7958b639282c92c5a1504290852b19461c945ff95cf2c560dd430384250dc209bc315962f0c0e109425085510d460f04b18923d0e821fec0b887dd2c6b130498f8121015e0702b16c72b2c5958c61e086a30aa210943038bed0fc6209c60a8649089558b639295cf2c560b245ff962d2c62328ab19c22f257558c61ba8a5d14b24aec11395a2a5771ab495d562d884a0dd430386e104de18acb16962f998248dc2cf85b50ca2331c3578846ac5b1b842a886a3078248f4250817115e207cc0e381c5015e048498f8f49098158ae3958bb0ac530a742189384ac4f048425e562587264062b11c37f04de0d5ab10c833109d587e1ba80c527aa4a42a06d40d263d587640e853a8f9f12e43fe87ceac37060428a56198aa618bc41352c3a5860d5ab0bc4a90d3158563178740ac2705140f1561185d200dab07c5070bc20d5ab06c3cf08b1550630e9540ac1703c4a0a4edb9db61302b04c1812871558eab195d8ac0f0dfc85956058d724be2a01c529018a4ee294dc26f0592500c1a941938a5256a20c7d4391d56064c0c7929aab270b84ac955fd894218ac13786e10c0e576491e86770cfe57f2b01c63f0b3158060878130abff55b453755fd8dc2205440d92f9257e17741ad55fb88320f2aafcc1572a1d57de05d81c6abeb10a4283523d884a48f2ac9c2732b2557ce2f585fd054157be1d695eeabe3011c0218298a56747c491b92b3075a57b2af7d1f1246e57b620d83caabd7181c3018bf0abd310bc22e55e78066065a94fc11d032d1ace359929ea3f7184c8fd55e58846114291ed23d2bb1578e0d082a0abc3089c15055df85922bb2aeec2e52611576e29480c5039550d62148508a52f18a494b5267a86a499c1b355bd8a2a145c34b85fd06cd0da6ade8368abb31284aec4e8597da1f8c74255d9884a141aac0d23f2b01575e1d583d0abab10641e755d38c561942ae8c3ab079516b620785acab9f0dbc395928b2b6d57360b48130ab97096c11f55c98be6146aae3c5a1198d57164008846ab8705940a355c18942141aadfc3b30965320e64e8c830a6230c2a0bd4172b7b17d438e55bb88b211740249264ab7305fcada55b78e4a2bc2adac2e5070e0da282fc3bf094614cc82f887aab67185433344478c7219942238d98ab6308cc15c519f84e6467aad7c163028d56b6068847cab5704340a355a9818a07cc0e355a78ace21a48ec919b0d3a182483d83570cf6176c92655a58c121a742b652698866145a171c69705c649a428d55a38a42567aad0d5a30bfa09e413d95a0ab470d9cacc818724fe568601b83ed08f553e631594f8ab3f565ca29959d8a2a145c258959b887e00daaccc23d0429565e257843d0a254e6621980c52731494e2199252ab2b09d416f8825044e09d473c88250c42097c169804700de4b149015593844e0852ac8c17f2b1f0b7c8014e83818a4f5422c8e831049563630a82750535510643485db2881562e27a95898952474a1f9c41707e54abe16492aeab0f18c42d094f8ab0b14848e3558389523aaaa1fc2e506cd4d8e310943f26c60a7aac0d32105a604c40fd81caaaff060428d557da10a493295cd3a7257215a2ab8c2e520054fae2e393eaa72f10649cb51a58dba4692a9cc5fb2ae1019e07880668f9b03b43e644ef82ae13ba05ac24301691e76124879c85fb059c17e4a2f80e628ba001c053000552de0a994b6a6eb15649ba535d82b64d72606c6e91819336602d8cd8862f0dd418b43c5880e0f12a79c0e929e546b634f91aca9f31814a9c5415821253e29bec81926f95016a228b8ca6d718cca0245df8bbe50522ebc5d726d53a1e3518e8690af179c42b54c982aa5322a6ec0eb0165535e07394d6a567156495954b1882653729cdc15127354f9e0a6948aa6ef03e4a58477b81c21dea90cc24d27cd1d2e1b692188aaf106c9bb42078aae081a2aac5570e950e9e2aa83a6a59318649645559882e5562aaac2632aa9) (q (ReplayFast.packedGroup 6 0x5ac629293a0ad5f2cec2448b1485ff0bfc34c56ad871a5912b55c5130356146a1cec39d24f55aa62fe8518ab57057cad556a7870651a28d2c62d23495a967b9870caacf5a7c54852a18c724a82931d26310c94a862d9956723953b6e3058edb25415a8e29a86f0ad4318f433245d78dba175ab4fc37325155a0e37091b52d054676299919ca8d318d49265419a8d22afa9fdc6270c0a55f2341d3fb10d117768eb8e888baf175c34192f9257e21f4a0c45d78bba175ab4ec37f07062e7ab4dc1e703c6028c06c5699aae615a2b4bcadd159614d45505695a25e446c25b8f74ad27106ca3d5691882e139ab47c2a10412371ab46d05122220e5c874568ba92207821b1c18b06c55a2621985231a2d4eae04193aaad0f0e3438c568586da4aa28cbc18b232d1c6e1c6871a86d30e2c0ca8368ad073d5442a556b830255aab40c6132bd159fe217845aacfb0dd416f82752406209411392c4acf70f045cb5679871a1c72995c10502964caab3bc38d249159d60b681fc86830b740978341062559ce31f8596aba70b24ae9553d88320f4a8efd1df2a7959c6164862b0ca559be02480470b0559b620d9412acd70e2c73156698b3e4bfa743c4a11d0d59861c6814503cd019e3978066ab030b74b3252d388661172953c1670261083e0a184ad023d064696991d50662083c34786932a91063617283872b6a064438b818d24bd173e13a836f24722b4a15dc1ed00a24a9a033c0670e4a173cac08baf05762d1c34f96578b0e1cfe43482e3a3b2532a15dc5cf00ce1c94171873f0575583e8ec8f5485771a7c15d8bfcab2b17dc34c558185c61c940339580ab0b0e1ca1b558194a62954ac242e380ce173c392869f2b2a2d1c2c3886923b2598439280672b2a0b8c5fe82e50a5209d41b78e792006209412f81832b015656033872505c6173c6509595175e0dfc34f858710d22bbc8ec881117fa1284b0781712b515656392806705c62ff41b6959485c7173c39280670d3e18341a8886923b20b8c5a396572cc3532c5d756578b9e019c3928ca1181b1a7c306835110d220441d0d5d902e255c2171c0670e4a173c34f82bb8c1a0d444388bed05ba0d0c1ba8f7725760aec65f41258d5a0b7c6068f8681370b841714067824a173c36d86050d3e0d44438886923b2019c04d83a0aca3060429081f32c760d5e0f281e31c8252440e1409b8a42060428b842106fe09bcb284067824a0dfc2e78605024a1a7c1a888712452207c43a87cb2cae598443491d90bc20d5c04d85d90bc20b2415e839f0ca6038c2328067019956a629483752b51596609081c2acaf173c09287252cb20dfcb2b56678c82165ab2bc69f0c0a0d4443491d92cae1784212835305ae2cd2b2cc12506fe5962b32c3751eed596616e85cf0d3e18141a8887117da1c94b30842506ea5962b30c1250b9e595e34f860506a221a443886db04de4764b28cf550c56209ab13d4550d3150e60ad948aa11b127cb024f558bba19fc1a94d0d8b3e598a1d0c12506fe0e842e78605024a1c9495c8a708743173c34f8605024a0d444389229069a1c941c7957b04de0b2431595b08577085c95041258b9e1c94b3281250742181434f85210302145c28a94390bd610e43448b5d16da18a4244835110e21f8c40f953d0c9e0edc1e0859f0575306e27a9356971704cc1198334874359943928a86824b5994392812517290aee8e58ba4824b173cb32872518360df44a68951150e07cc34f860506a221c443488112cae05c4b098b8b2c962db4164881f29f2167c0f280d12cce2c040f18e41018e18ac329840f10ea1f2c43787f924522fb4250894b129e1b6c9ad8b5d10ca124cb13853d0576049418e965085771fe434f86db04660c8c15d86d50bba1aac5d283c12542130425c82f10563132c97c4125884a1f8c1be832d066e0d141d082d3024a34347aa82b1104d0496092948b03da4c7c3c384b7101609248465627ac4e151c0e1828d2cc1599eabd96632cc209643db5665acb6306ab31c6ad06861b52b30c5430d9614f4b2fd0bd215959762079508acb70df4aee564f8d121b527c3c2df1f0d5936207880a98371c94b278c1b172a5934392964f18362e542e7869f0c0a0d4443a87cb10e2207c4a689510a42567c173803105924a5c1cd839f16da0cdc0f584392376151c28b84fd0302051cb295299878254f260dd61f0b9e1c9460d964f0d3e2f8429492989837593c2e7869f0c0a0d44438881f17da1c9460d55a1832a56d260dc2e508821ba4302869f06de587c8018a0d1412061c0c182c90c5653e492f86530b3e122460d9659166a552c19b95a119321aac30d91cb0d321b5427d9140ab43282450682e50c0a1a7cac392a1193a085c32095a0acb30d0c95d8f77042e4a8464c5657abb257d45ae935b16d947b60cd91ecac9f173c34f860506a221c491482c90c560afc40f865329f2103c43787f90942505c43a87cb2c9d4ece073849527661fb215fc051009a0afab27c39b2c9e0e7ab2ac0f12a1158d61e09634aca31a2c36a56278a8e07142759626a5335944164860506a221d43e5839b073e0cdc0f5854709ea4a6475594390d2e062c0c094cf2ca70e3c197529996ba4a641c38a98aca318ac1648605140e282c1a8887110ea207c3e594f90ca60e6c1cf840f2c9f095407881592a11593639f8b5cac97) (ReplayFast.packedGroup 6 0x55c41c540d8782503499147b18f2e1ec2ad3c3812b4d4ce630183c1267249d28cbd1970971467635b919cae93189c387542589425092942c26f0592159c94282bcae8f1684427574582e21422ba1cb571d994ce692d962ea32f07cc8cb5225859218ac36d86030aa20dfc137856710e221a443a9229103e209c8ec87cb248a4ce4b3895d32c460e6c1cf824901ce11942d5934b02b24892b1ac4a12c695d06ae49678acfb1884b3e573f8c0a1bda916d5d9245a49d2b3ed4032cf95ce602980510b1d5cde01e804109855c3e29480c52e1b1884b87529f870249343d392cea4af18cc29a8708a38310a4b9b4f3b90e2207ca7c4bab8b7e19a25d4c63b16a920e641c85ae974f1aa48334ba190ca503c9914a818c8611ea0c8c19115012e6623d8b8f882a0fda5c2c2c9252d2dde30686790cda3b2c7584b558c1e2d525b3c0a9253d2d5e92b96708a4f0454051819683232ddc5d38b990322149c5ab419197322e9c0c88b8508821cac79d8b8f084a5c345d083c117522eac299905f22d2188c31988672bae11ec5b34ba9974e2e6439586a903222e145d491c116ce14c48b4570d974e2e64395970cae6f18cc82f4f3b97323cec5d34ecf8c221ca43548eceae6b18d482f4ba98e3e21e2216c6b7254510ae215842d00312e9e5d48ba717315cc631a8708ac9f06049b24ba7ac9e5cd4b278bab2e622e9c43c8b6705925ce4b9b8b56ae734a5c424873b24ea2ddab98d7312c9f06445c286b716ee593c8ce8b8eac9f2ddcb048b5724ea21a48cd8191170a2bf635b96a6832306445d08b9909ea593c57e87df8e5e23820c8d64f17322ea430487df175606449369738ac9f1aa4b9f8b9920ce1804308964eae7f1cac5cc573b87063a023efc7270fbd3df60f9973c83232d9c0c88b9892770b241cf49398e1e1bb443d4191ae76051449c893b2e7e10bc7be8afd0c7a1e9423d80d307d6584427a84e3032215327bec72b1ef92bf65d38afd17515cfeb9d8b572e7a2e9c303964eae7b1cbca08573b83e62e62b99c16d0116105423e4afd8c0a2bf2b27cafd0a561cac686c4f50a892bf6b99837d174e2ea46868afd0d420d44438881f2ba6552c27a859f066e593c8e94d0d974e2ea4b9d835110e2207cae984f51a195cee5d4869f16ed5ce6ac58b8eae672ea43ef8bab07062e9c164973309ea2ddc34f91d30d124d842cf86d5028a4fcc19b954b15f95cd60338b76a82313d42a647df974e2e64b9b8b5728222ea43928607059221e45b3848908464a5c42487df0e76112c1db9734a8231c845bb8b57174e21e45b38489059213d435486d30d9e50445d0901f28160f049d590c2ae6f2ddc383806728061c52b9ac56727522e848f88afcae675ccc3158ba6ae6718d4b98d54517555276121949cae5f544c098572d80a2488ab95c1ed25df4bbca5157298832012402a80f925a15c9e8728f61096e4332b92c39521fd5c8e60a83c12819465e275854c908b21142929196ae4304c40e0401980321e040bb571f8c524d82b8ec4a30a623a22b8dc409081a551ab8cc81f0f7519ae298866aae2f04143a45715884a209a8fdc6e723f5586e290961a8cc71adc33157138dce5bba991c6a32645163e35a858eae13184cb3f418d8bf2063260ac6a3182957ae30295eaab330b9cacc451f8e42147a422c52506e6062c1b3868b2e122112b72d1f901165ad602a847ca7af01449eb54118d565042b4dd69b01f2079a28fc51f2e265ad4b7257138bca1c5279dc52b03023ceab88c61f2ae95c3e22e8459277210c4a8392a4ae1b14ac82c4f499e921142b85c4a1093e31c268bc5211a2d477e21191deae1317ac38247278e4e3962994c14b26515c1e0c081e0a6530414994570584de0d4a94bc607252d1c0e2958702ae071494b5d43cd87520f3297bd1b510264bdab66c1f32d9903460688100ae0318f423f528d8c7a4a32988c15126214bde97b8508ac931834b2456ff8aa2182c9a2c6e10c6a09bc4134f739ee61c422eed3450a6a17723ded2bf11061ef439e84a30a661c442ec8508adfb0fc427456fba4f632b2b7cc44924354d1631985350e213cee28a85170d123cea331c6330a6e1c422dcc439237255449a2428b8bd617cc331427d84fa0a2c2ff43e98b7218e41f48596adef14a42a556f59c8207823e7c55107821f3a05ec0bd086a1172b66c52103025b32b79d5612af95bc61378398addf156cb0b4ca5994a0f045f256e5adca1bf2b74c0252dd15bb630a866287330e641a9528983760a621b2c3650bea4a22b75c60506a15ba60388130a34f18748d356e787d60ed2b72c6890a255b8e13796d4adc34b8c05b56dfa3ae0efab6ec627077d5b6e16b82f88f531ea417c5369870a18d41379368adb312a498046b186f21ac2b6bc71d0be6345ab6ac63708461d02b23c4292c8d5b4e2fa829ea85b148ca1656d18d2e584421e851aad9f21bc3fc84bcad9b071cb1d949103c95b2e1e383b4ab37565cacd85128313062421f851aad93185414f56158aa658522c7c62d0b1d5b1e2998abea3c7204c39d91e32b815b1672081c0a733148c9cc56c38c06209a20fc3d1083d4dde12c9376ad832fa4611848919655abeb578b08ad7f0b94b5ec18b200558461739610ad7706046ee56b9abae1d5c28d51af870246bab5bcd172d6b17cc38a56b38bfa10f421f8659006d))))) (q (q (q (ReplayFast.packedGroup 6 0x350a604ca550ab2156c655947719611ece3a38d970aca55dc703433d8d2a1a1c60494591862571419e86d32f3a107419683310f6651e444cc1d503f91ece2ad855d0d0e1b4c27a9505083a1ecc29f94788f6717bc2fb869328c20754289847b2a6a38e219ecc092b8a30c42ad855928b2295436391dd2f66150419e8dbf1b6a359c6de815d00ce03c420684f3101a1ecc2e5824104c609746c08d9b007e5cb23d9c72b0b3e17bc2fb841708f630b219ec5411a6635ac19e80ef00ce0b2c1cb8db71ba2373c44c840d28fe098c18682912556343c66f948927b10cf66b98d691aea1034128815d067a1ecc407806709e535ae2a082ef28fe019c16682cb11320e5ca3181bd1ad522666c18dd11ad2373c01f815b081a13cc406922300a6014444c8dcb1b3a09748fc57b3843e1cc2b8fc6930d2a1a3434381d503a232028eec21f23b957162ac855b010602042e551dd8e6231fc3988559181230c40338c5f0b3e17e42f391dd0fa6569410b829b053a06cca3651dd90de159a8c8c06718c531fe0338c688f630cf43d893369863156c2ac8c090b3e29542f785f70586099c74b8de9082e11fc10f8c2d8d2615642ad91dd186232ec6608c2d232231fc30295c498635ecc6638c310d3a5c7abd9c6030c4a19444258849248e1cec2b38c37109e3222bd7c06718bd51d6a298d6ea8e305b407b869503fa075ca384dc38c9a370a604c5ef0bee1a4c34a868d0ab61a1c10f86d10daa5ebc39884fb0a7a3364289847b181251d471b4c0980ce3114604853118a15ec60ed8a2caf5f1a1c36886d509ea1cc2bd6c6950ab6157c11f832d0bb60e3abd5c5f90bce156c2af97aeaf4736dc6b54dc19b8238c2a5dcd792976359a52aca532f462ebc52a85ef0bee1a542f39202af471a5434397a32f565eb4bce86d3065a0cc420e947903aa2bbabd5c21f2f555ebe6e3936eaf5b1a1c36857ab8e625e960338c66af475e8c1a197a4af53364c2b28e00af4f17dc2ac85e70aba11741e855179ada33946a880e902a6545abd2cb47066e0b0cab457a3af421d1c52a8a530d2617e434a85e70abe157414e81a7017606e401b811f027e2bbabd0c3430bf2179ca32829aaf3f4fe405d925e9b3f04546cf579d8ab2156c343825d0da65e6e20e85caa8eb019ca3a579980ce1cc298ec4f526395e5e302926c8b1f4ad4930858eaf2b1ad42ee5791a1d245441ca9050af1b0b24874578982fe2502791c3832a95252630d85b5271d25061c38e72924f106c14a48a3ac221a622d1c5c70b92022a28fc5a31266016c02a84f50e56249c23e89192f1e14dc29889510a3e24b22d1c93309ea015402d847d1232252449385a3125a14c4451978e923f45fc791846922e5228e4998725123e46744a845a38b4624ccb0488a2922b0f748ba45a39292016c02a979112a25e242d18941122a1224bc6979523095e36937892d1266015402b85432f195e462d18941122a24ccbc896b512321224392979580b60154bc9cf1f08de45c2b5ac05b2d695e462d18941122a24cc02d80552f12122439291848b4724cc2d1872712a1168e02a805b1266168c48c97910a6e13d4493579180aa016c2d189190e5e5e3e8c2917708d23ca2bc6d70711455e2e2549778af1311f448c578780ea01c427f57858c7a016c02a842f08fd5e0e31f9642af0318f42f58660ab3b565c8ed959c90a30b244289670aeff16dc2cb4763808e1d8abbecc770a66323abbdc67728d15de602b805b09d15dde4d289a3006d464e8c996d8aeeb08bc74b577385ce1a62ae4c5212c750da60ca83690d2e5722bb8c395222d546e02d951aaec3187c38252f7831639ca3e7c6a30f9d44ae70485f30e393dc688c8f71096e44aa3dec4a32c0912d631a84b48bb70cb40ed833086b714cc25187bd25ee0d6c43d85db0e215c4ebb097131c1210fcb68458da4f649842c6439985ae1a841cc56fd8b3e213a920c6b92481589e35686e70bee10fcb1355958dce565428d56c3893e1adc2eb50c189424302242c43b01a61212b07c5512d8557e607695f88cff1b841a8887110d2583cba8467d8cfa19bc33b867f10b94d9ea6597192ba54b2e93a930f264512d625a92cb0ce64d9a965d24d0cda12d22cec61125950fce39e888110364afcb7e43af8b3a16641d783f2a48318bc920409f813e00dab0bc6e72c2d5bce34086790ce251061c095612de651041a8576f8d5a011c0228314aedb05fc7c347378ed21cdc02e8126a93b0144a4e576b8c764a92ae4d5c90e395da63408508aecf04cc26a56e38dc25b8abb2c5e508f54d4e30493530acd5d6ebad84568a3b10cc28e8456aeb706fc22d5285aeb63052912c62b244a013494255b584da56d2bb1d0cd0aca4192a95c1cf2a555d86ac49233082a2132bafc3812af95d761e0927520fe46b2badd30f24e95d66557853315595d5e1ea97558c7a11ea84dc8112135475e8eb925690c30e14430575387d611eab54c52103165aa47c356ff88465bfa430c26f10c15bf61c09350a65f1e9c38751b3a4f606420a1d6fd07e24654997814324fd46868d0873d23654d46387870d0bb64d425c5cb8b09ad477e1e091deaea309bcb234e838a523a0aba7c4a107821302ba6c5351d015d2e21284a10c160f0436e8551174221947438817102a2fb43f188270ff23054228844b0c5a1304127840f01da) (ReplayFast.packedGroup 6 0x51e46d093c11b724fac6b683951be20ab467e805501ba4d7402180f5013a00dc70a80d4a6bb03749f594791b424f046dc824500a251d401e951681bb4f046dc94791b4200f4028824527d635b46fe83951be20ab467e946f03ba0374231935d1bfe1b2c703546fa8de381a9f5d3eb29124b8ca38948719c951c6a558d51033e38029e0d47119fa5284672808f27d652249e051dd820e4772a38d47129430a346ed5471807a51e46d094892942361c121947500a251c46ed95172a1f06ac70054a180aa4fac971804728ca0a241778ce5272252ac0a58d511b3e34d2a44cdfd01da03c46728d6d290f06cc6ed547984b62062a3bc4c5108151d66fe840d1b0a1b346ff54719bb606dc700546f8c9a1b2470253eba7d60c846f885ef28c71c741c180b8a7d71dcc9f5541d898a156c2ae84cd09a237fc5c78dfaa7d7528c69a53d980a209243a153af801e02c29a1cd811bf54b6634a8687050e0c4ca54520384ce197c2e551dd82a6049a8dec17d24bd27e62fc85e713f1407e3129360821f01142af855d0146043c01b4e1583be047a6fcc1bb1459372e34a976f0d0e5e7a6dfcd9d1c1536d66da8411081e38626dad3431c51367670f85891b4d366e2ac855d0a460f426b5c44107a125464a88e3c98bf182434e952d0acd30262fb85e72eb529266728ced096e333a4a8cdb10b12385246dce3d1c0e15946cb47bd8bf2179c15047179a5252346af433d8bf21a546ce41d58bde179c333418d83ae47d205cc21f031a29740ea80b9067a17bc2f387170d921ef407e86668e2f075438b833d0bde179c4a88dea831b075419e85ef0bce063446d8951851a199246dc7171bd506360ea804301720cf42f785e712a206343648667067a171c1a3826901fa236a4a8c951017209a40ea80af00861c5c19e85f70d2615641a385c7037e069c06280c10a321dc496d8a0d13be260c304972292a3075452480fd12a12926bd080b8948f33846ed84491bc1075619e80b903aa1d1c5238c0912a302e41a18717067a17bc2fb86930bce156c36687bd00ae015402d890d1492254423f84e5299626bc4fd96210f7530260ea80b90686179c2fc8747067a0a746cd872f01720cdc6da4a478bf2179c168829c8f7b0d1c36493ea83ab0dbc2fc80b90bce1d1c15040b983aa1ef4bd180b9037e51b205cc0b90f7a28262fc85e705391ef638b833d0f7a36fa4fcc0bb05411ef61b78695067a02e41468c09065a0df46c185f70d26156c62f838f2ede29644848a47129a051436d86a10ad20b5cb5589f90f721ef450441d58ab6157c6b5945d03a936fe6f5865f1bd907566b58d831a6617bc2fb85f90d2a179c19681d51b7e0e3c32c92029b7f360c0ea819d2ae20e3a6b5c0b91ad636de2f385f9053535ae05c879c9073097411f40b98d0e20e436a947f01720dd4343834081730cf434388390da61b5432f85c728fe011c699869506ea0c4c09680b89073011c699833d0bde179c34388390da2199439794a9050e35aa41cc0471a6617bc2f386870b8e1724363947d0cce022c3da8d828f3b17e42f393b48e2f36dc19e86870b3e1c5c368872f0daa34cc2f785e70cca360c0b288391b0236fcabb879c9b7f011c12f92d88f3b17bc2f3859f067a1994323855b0abe5174a37859f1b0a360c34a832d1afe1e726c0c55b0aba13741fb4d7f81fe226241cc59f0e2e1a1c36a85ef0bce0cf43328d8302ca36dc368872f0c8e156c2af807d010602241fe84f7083210546df945d113220e43ce946e9073156c2af945d1b0634cc34a868729520a1c1448313021a56aca7285db14591e7612a94a11b0205646bf80510f3a36346c480f10b1220e23cec565040237f46fd80f10f3935fe6bf85651b4136fe34a855b0abe50726dbc33d0d0e167c38b86d10e5e15646554d438ab6157ca2e4c5f9a661a54167828d1032317c19640b9a4be179c2ae93f7017246f238bc59f0bce0cf42f7866505860cdc6a1833d0bce1c5c6db8a25803a1cbc51247178d2a156451e871706fa086610c85669b6f0cf42cf83431b361cbc19b85ef0bee1a542f392031b6b0b0c59f9569173d3676a9f83669b3717bc2f386609a87167c19e85ef0bce350c3304d838ab6157ca2e936e9b03521c6b14d6bacc60d0c34386950ab6157c189831102d235ac12f82892f560b4411f810d01160cb427b94e52f6256aa6b5c6950d0e0c4cbd1947127f206b40cc8a2c9a870cf43978cb6997717bc2f3866498bf17e434a85e7053a30241678331071e5eb409f81df145930262fc85e7053a0b3c40c4a55ab8e3302230c2630ec6107423047b38abe1574a3a433d8ab2156c19e8c090f66407c36686c90e8e106c7158e071c4217dc52a9359179637b42248e33037e33d252ac5f90bce12dc71993af1a511ece19e8343181229543438c5f0f661b3c39580670ab631a45938c63275221c440f95868f671b2c3d98e3c98bf0d1434a868d0ab2156c3438cbb18be019c71e893709f613d466c8e150b1220646d84d0f85ae0bd2618c2d70f1d3026bd98c08985b01f403a86930d2a1a3434381b1033e3202604c33d0ab615646048747203e106ca50841707fa0d0c366859f14aa17e42f38cab144e32c459f86030c4a38ac6cb8e150436087c65b93a91bda21c440f865105860b3414e8c2d036635ea616c15b072a543c6fc84cf0642)) (q (ReplayFast.packedGroup 6 0x359e68e81a51aa9356e6fc801299bf524c11b8d89099e0c8c6974cd799ae524c66f4d3f8ab2156c3438c3f187a30ec2d086cf0e5e310267ec05719f934560ad814d1a752c6602980511b4504fe015813f01a923967018e0e89cb363400940d782b2374205acd5b1c3e3504b058e29294a384a056c013016a02b427280d7035a5e9a06bc0490bde17dc2ac8d072f4e35bc23d80d689cb02d468a8541002655dc0568d67033e06d40d88b1928f6021c04484131b6a03dc02a80490bde1a4c2fc855f0aba23940fe803703ae074c3df948309ca1c7469b88190172376c6d68dfb1c3a389c69f8e371a46092401d80ed02ae3d42056c0b5015a340c0db8cfa9acf5a4c00940b5815a004c2ac855d19f2541c05a4d478ab2156c90140b59af2366c6b1824f007e35cc2078dcf2aee35d405a8d671b7e03cc6a387952ab634b41918d65266e37d61778e409a8f043c6a387531aee15642ae949707a23354220809129b902d62ae8d73016a03b466a8559292e35da05acd9b1ac6350c6b28dcf2aee35d40878d791ae6103c127803f00aa01242af855d016a335404e803702060434696815127ad02d66b280511a8e35e46b9840f1ac6093c01f85590aba024405a874325c6542c1e840b59a8e02446b295771aea05446968dfd0882390417780b49b9f35e46b9840f1a12373c66a80ed1bea37fc0aa81571ad25ca46ba4dff9b36358c6a18d6500a235e4127803f009215642ae874325c637fc6a38d6b29c537fe6a18d6500aa157c2ae80a31b3e00dc696810327ad37d66e78d9b1411373e02a855d0abe012404e803701ea1a4c34a949101aa373c23f811e9b9f17bc2fb855b028258f26dfc68709d61b526cdcd9b1c0d367602983bc9b3735e46b985590aba0984a32949305de3424abb8d7502ae3634a4b803d081e3354076939127b220646b24d8d8bee37fa6b8c30d28fd35be2af855d00aa02746b74d15802655dc68a4d6f806e1a4c34a81d3039e047a472c0550d261a540fe88e503a6047a68ac0132d2624da58ccd9b1add02b6009855b015a118c7118d1491cb11fc0fe475988c65a5a056c0130ab21d640568d071ae111fe0bd91bc815b004c05680c51bf902b66fc8dfd0bee17bc063847f01591d6600987591ae623940d681b12f4d2396b498e1f080a0f5468e8dbf1bea23940b58b1901fe363415a8da69b1b01248fe84190646386469c939d0ee64b8c7084b199bea0abc6de48e59bea17dc1ea85ef018e11fc6e788e5072236f2472cdcf1a3a012434a855b0d0e4b646c6831505e62c644728d9d04b21b5420c92d69b7f34742fb85ef018e11fc34a855b0abe1a1c70a945d1b7e38046e792d91b1a0c541798b189c03156c4cf80ff009215642ae83d11c363804294971f23e9385601e8e1f009a031c6de94a704a655dc70c815710161d4c708c5590aba0f4470d844108aa54946754e07aaee381634386d49133052cb8b47598026100444c8d772d26039c2ac855d28f60f44220845519aa023c05987590fea125c32393ab2975226644c80129c0738942678d3c985b127c26048998bee0f542f780c708fe15642ae8e0107a202b606397a7033e17e40db85f7015a366c024855f0aba14a4a3d80750106021c6168037088217bc2fc9291258222640a0871d0ef637ec05c4e018bee06d46ffd13b1bfb15642ae83d09b8738f46e18e209bf731ac6784df98ab2341a6f8ce2f1c1e134469e4ddb81721a4c2ad8e2309d231aa68acd151c3a11a47084d818d3a4d4a69bd45f1b0213242668d369b0338342688d3a9adb0584a784d5180ae045404f4d1588da11bc7054ce5882a360206ec1370ef2203c27840139c0203740098d15036235b4672815b1bfe14f47034ce5802634540d88d6d037633940d2948b1aa1372607494149b731a4c6d9c05700b613926c3c109026d34d602a924299fb043492f40dd81ba3802087c055021d03767018dfd19fa35b407880dd1aa2361c69a941d2829361e06e86950d0e1a4caca80131a2a01142fb85e700ae043492f8d87013a116c6d0c21f0a5d361e0098d15021a011402b80dd1bf133f600981b11a290c4e97194aa81bb004c0d28d148027004c06e8dc9024209441268db925b2361a009c0dd1b9205540098d35020a33f46728da1024e52241894da181ba37241798d870522376a67ec0131a6a04146fe80dd1b9205542ac80ed0626049c17782f31b0e0c649b74313820a013c6fe80dd1b92055401e855b0aba1d943b5930d24460ff42008dfb07ee131409b40139bfa03746e48155007a38549a1876b26ba36cc67e804d0e861e4c1898d8705e6049c009821c813f157c2ae8043013d0c4e06e8dc902aa36cc67e93430ed6048434a86871b420bbc1898127020e543c6a84da181ba048496c8db90ab20c641568da09b6737f49ae93430ed6385402b80dd1b92055401e8559278236e46d98d87008e367c6a88107024e0bbc18c947f1bb63684702829127b233949718df09b674d0c3b58dfd26ba385406e8dc902aa00f41798127000e004c6d953c181ba372409092d91b0e53246a881d92aa14d7606f80e701da03c467e8ce51ada02749f15343a91200f46fe8e1501ba37240aa9223001200143cb87550242380490c80b11b0e339496c81b5037e5e8a70ac3fd081a10049a18dfe9be303aca5540dd82421a4c34a855f0aba) (q (ReplayFast.packedGroup 6 0xdec30a801d0e5e2872452c2f31ec1206639486fe8dd70decaf842198432191c37588190dd6086430284b5123a2294219842f125628cc48b48a58dd6188499a481980ee010c023807b0c4209d4169829c8dd70e0c37588192f12229240cc2350432206443d873b24ea4ea447448198dd6086430286270dba5d24927927b0cee1adc45489b3116e27844588818916f09d4ad088b6916349d44388425245a209c0b895b491531bac17282192f1222c446788a9117e49bc68092ff0b3e16d494288ca9153156c37491932dde22a435593391195244630284b48dd7086430284b50dd60e0c10c891d24ea21a48cd8871103e1a7c302927d249e064435b8923059253e494b859f25fe245a375c2190c0a244425ac38509691b6639d96ea8433274c11a893112b60864306835110d21b64375495b8d4223a210cc9310432274c4ad8383009226ec304857b139526ee47486a113764214a3449bb80860124b8486b5130e273c95c926d0ab618e448e92531375354e31c977e8fb7185400e4219808e01244e986150fb6354c4b783830d3a182410c836b268e24426a9c0470092185402183752be6116a25ac26f0969274e49889d294671a7c29a9424926328cc36c92cf10d21bae1c186eb0c6a24c4137870a9263185400e872f12611b6630a86d89a971ad4b534a33946621a48ec823511fe35046a4c93f2f12234a6a0c3850ad128ce93a8567146534fe309845a99a70dbcaf847a78f4e5baa519ca3319a625da187c1450665086602280472be20c3c161833704311676394859c9a77189c3284cd78c22335a69cd0cd08923a52675c047009233aa69ac6a32e95349611982f69133013c44c4d2385e2130268fc42520bd34760278f4c9a333b248b58449230d3406bc488a899fb18143794cf98a7a1c52679d0072096159481d4cf1835646e2676c69f0c0a5092675c6ab23dd33a6310829c99c70f7491a4cdf8d463b9a66ec1f303c5335e394957499a71864355966e99a30b5c353860d20f5333e35682dd2c2d3336302927c95830e0493d4a498e564c7245dc8bb0a6e22b240cc8bf0a6622da3fad52508d24b9a1e6c4130799165606c802f005a029405385952c7e0fd23b6c2591bd115ae90c876d29910a5e0e1829703890e9643c913d07f1047e305856a816b02d48b0846922b102d6237846d22ad017e02f80ad016a06b40dd8d76816b017c05a819b015a0e943fa40b580be02b43498695023e02d43fa86930d2a047c02f81b5103202d40da8d029033039c70d47f599f2039c6b943a580be010c06f86930d2a015405a811f08fe40c205ac0430abe157469a405f80be03b40758dbd01c234046a180ad1ae602d406f8695074a063419a43a580be03b40758d831b7902d602f80b501da02b46b985431c4102d634984e3016a017c07080ed015a004c1db85ef0bee179c22d8d731a72340470c81f31c3a11ec03180df074a3d1c6aa40b580be038407680ad00c6004c1db85f70bce156c2ae950508b635cc69c8d011c32387c70e84cd03e60e946aa810f1a3a12dc69f405f815a335405a8ceb01ce33340f9805f19d202d40568cd500c61fd42a18cf48feb004c1db85f70bce116c6788cd10d26156c2ae8ced09c61334a828cf3074a334c0878a491a7d0e9626680130ab204249888ac107822a3205ac0b500be33a40568cd50bde17dc349855b0aba0e94271841507ea12040568cd50bde075ca318ce2874b17bc2fb86950d1a156c2ae868707f6336424080891032525205ac0ad19aa02d4678805f19d233440568cd500c6037c34983a52cea138a1d2cccf020a004c1db86950d1a156c3438cd9082a292467684cd09dd017e66887f519e21344667810500260e9402f846719d51fd60568cd5016b06c467740ada93602b4078828d1bc1017e02f8063016a04da272c3a507bd02d63bb87d707bd02b607780f11b7901ae200922280cb10149114013802655dc0099693002613942ac855d292e01ac3fa8249016a3814056806500d6090440c406580ca01846858cdb046e519417793912a2127e607c94d28feb02d46928e0500d61fd4a3283051bd51fd60328061015a08dc191972b1a8102d60358e050026139405685592926341c11b81a506461fd405a9493046e0c8c030824f19be34bca0a8d488feb38a41278d9080d7381400984e51b6a02b402485590aba01ac70c87f5292e524c67681a51aae546469d8cfd037a27e23fac06b1ab638340568e1901e238a4a598d1f007a4eb46d6449baa4e1d0a035c0130ab215746b5801309ca02b42ac855d1b1a13940098db51c0a35e46ad8d9f1b3602b40ad83371b7e35bc66b8cdd0e8601ac97187f529c6126c68c81a51aa5126e691947b1ace069404180890936191c32682d31a95348e68e84671a4533766cd80ad02b60cdc66b806b0fea33726b7cd6f002536fe6da8e051ab6366c056815b007a202c6d6c7871b5933766758ce9093611a4323864d199a337407c93bc9b5b07b40564d9f9b3602b40ad8337002601242ac855d28f60f4403a84552936335c3a1806b25c61fd424a8e0b19d6538c6aa80b32a4a47cc68084cf1b3e34e266bc03d007e00ec66b8cce9b372c6419194829b1b525ca4d4d798026156468380ad1c3e03c40ad8db51c26014c6bc8cf31b1300eca844d79802613946b7c5590aba525a3a4c1070e91) (ReplayFast.packedGroup 6 0x6c4314d79803649fa6b7c01b24c935ae00d925e8ba3006c2e84d67803647f26adc01b23f100de00d80368117006c04549d780360cf44eb438b8dca1a621b2c17f07160d92331d24124c2198a6abc4af09520fea6aad32f2dd5352631f823e8e6f00f439b4d3986fe489268dc60d2e8501ae029806a9a031b7c8604cff86ea372a1adc6b706b533ae01f949c99a7182c94c4a598dbe5d42529c69f284926ee30189ba8faf014c3eb48cbaaee232a526c6a11a1d1d663838758831b03dc0c643af8be60eba521c55f2ee528de351974e944b182cb914a1d8c165032501c69f23c524fe0a5893e89cb0ffc272436987160da2174c4ab2dcd083e174820e86831ab41a049e18d5a48524ebc6ad2351274e35693f8939f1ab4a0043118d5a0c42342c6850d0e1a2417e49cb8dbe48f24ddc625255d26cea3d91fe93471b6cb2449938bd65aca4c3c6df2c8d25ee30792a092ef1b7cb18496fa06e42f24b4c5f72a71256e303962e929b006c20e826725ad251671694d6927f04140934931875a541a2bac6ad0ae901ae078806a8c9f11243274011829604142688011291d24ae817839321e9248e39d91b505ae4e9c2ea8352923b1adca2047058d521c1248bcf1308fa52bc9dc490990ca503c60a456b8c2618f42178457076e004c93b4201840215aa18ac6ad0629240e071921c91ff03dc8fa48f389d65d9a474c01b24424a5246bc4d128291f5e20282a8893700ec24d40118ec21f5c066801107bd1d1601d80ed0e890c26130830928564f4a469c407008203c40ac8742919705a420c84ff0d8a1b34a8982fd27a612ac3e048a181d203c475f489d80361b3ca9b826923311f2619992c7065d1c0629b8abc8c9f03a4a71457f880e103c8ad44c3807a00ec72644bb856640e41c8902685670e5cb9242a9807e4c92153c151026d0a962448b64846b130c33884ba816b1cbc334407d8036022c96882670da101ee30785bf271d01de00d8057263101268a48ead089244fa023c69f1d965702022c5e50bea0a82021c26d0539008643886f2803708d4021859f0036011c0248021008a15fc4b74045803600843e4897712d20b24021807700f60b4c465804700921c94bb140438f92006c021802112ed010e00d889d0e0200744bd802180ee01ec3e482d30086011c024862111c60a7200ecf3b2751006e01088a1003600744c98067130d00863e480770086012403d8021008a0b4c69c40459142006c3e482c913450086450801b0f92268c16480770f9201ec9e4401f88de433a00dc2a5008a0df400f807700fa2284465801b01b2010c010804927a20fd405a84491c92119c722401f86fa232c450801f004201ec03e846d08d20ad49e8823f07ea427a022c0450f921c04526860d113a4ae46a442a58f921c040228a4d0c1a227435086db0c6e01dc45088cb0036036403d82a519fe3b3443888692c925b8c169893f1df20e241538f0a854b01143e48701149a183444e86a10db6234c15282af05660aa4b6a85a485531f2403b807b05a636ea152c7c90e02293430688cb113a4ae4b35893e808b01dc45088cb00360364380804709120a940228d8b1b1e3ba446b82a9071a41ca154c607055e0acc94b96d5108d01163e482a900ee011403d82d305923d72154c89d0f9201dc03d82f305520b4c16490aa85530aa43e4870100ee01ec16982c919d6438451b86c90aca437a154c7c900ee012403d82d30592430a152c607113a1b6c35083510912181c31b842300ee2284465801b01b2227400f807b10e221a4245881f0ca6193c2cf82a908e633fc1ea96d52ce60a9411f8ef0855312243038045008e0abc15482ad2daa36946f98d1b1b160c7c1798dcc91c717f422d48a19142232e00e87c914a6227403b807b05a6232a467c1ab21d1232e00e870114b24ea443491d92996334c4a648bf8d425a62450d5790e02235c321889d117e232cabc8605257250bc45048cb8c86515a45fc7c92af2234a45bc2f3200122a63928878913b227400e89092af223cc471801b00ee03643e488ff059201ec169801d1212008403e88a91dfe44f4875846f07ea435a454c01d00ce23a23edc37f25711f263e4801d0e02185451247c98e021c8c3ed470180ee01ec1bd95f110320b4a05ac0b51e1e3c442338f0c8dd714ac39597108433187c37e401d80ee01ec00e82d30dd6086232cc6a90e561c02223c603070618d4957925524f50866223801d00ee010c023807b04320b4c83286591cfd086610c801d05922932223c219003a29341648447043200745268077008a011c024807b05a60e0c7b0823512060bcc1cd8ceb0f9228dc40f86032ec634ea223c4470cb3086400e8a4d0e0e01dc03d82d30e620b2432c8049008a3d6c7af8f5d089214a44bd46598432007452682c90e0e1cc403b807b05a6086402489d70cb222a425b8157218e15042948521202625ec50190c3219203a4248853311634bc40f648a980924314871852912f6112486c46598086011c02486c70a7a1af42c08459146e25ec1e090c6888f086400e8a4d0e0e01dc0228043009201ec16987310592394474689d7096e3a4429e8e9284e30b5c9b4401d9152086440c95f10c2a007432c865f04e209d44a2427190320864138826f070a18d410c82d729964da43dd86b52452111c52148198c221aa440c48a98432)))) (q (q (ReplayFast.packedGroup 6 0x10441d911880431834010888e82671bac09944d78076010421286071e922672226c72b174d063e2958cd6826704cc0c78a4b0e5e0494449844d097e1edc1678668897f0b44334444d912613f40fa89a70e5e275427a89f3093e13ac2cf85a313d651f431d8a5683eb1854397883f0b46283a0c7c9d509ea27cc24f84fd09d6224c0928041007600fc01e818f10fe21f45f687f90ae212fc51a86a7120248dc11791f10d8e171495580c11d15063e27a89f313aa13ac09281f50fc2063c26b89a6831f049427a89f30d722754275889300820f7422689790c4215bc31787fb0fee2fb441987f30ae2213c91a8a350b3e14c49c788d5140208a40c7456f93aa224c35186a7146a0c5c48041f5893e010401e87d30ff2491c2b884bf146a1a9c26b8901134e5bf491b4133824a04cc4ea88a914ae224c2c789f30b0628d4351844714961cbc2b7883f0c2a15344158a0f07b21ff44ce85a3140207d42dc45838b1e27cc40089010d4e1aac30d935b10aa08a42c1966d271d2156449803b00824d6c6e7897914021284a0b87fb17da1f8c2b7931f0c0e292a2c7c041007a135c43f887d17da1fe42b78a4b0ae228d42c78801868656022c7c9010d4e30b22b8c6a327e915be01f80410e5e11e431e8a350d464c8c2b889790b3e4a9226bc8a914ae224c95a853324f6235450083811bd6250a099c9a7024a15bc40089f307ba1ae451f8553007e598c48089ff0d561b3c36a8725066e295c36e8e170a6e21f443d858f0f56200c11989d5093e1a9c26b88551a1e04cc16a8943066a0e1c46a49ff946a1684525872f13fe1c9c70b8a5693ff275451a803f13fd200651f880114961cbc52249ff90fe2fb4991970f12f1200651f8125134e168451a86ab13b61c9452b86b518be21ec409880111a9113601d80410846181c244844c90031aac4ed872514ae269cac58a151402415c4ea853510ca25e22b7ca3f134e049401f80411482292c5158a350c0615bc411919b1002213c4f989ff14ae1ad462f4a2b824a269c51f86ab0d9e1c9452b86b5145627cc62f887f1066162c1ea88d5028a555a62fd2571402562c46a4a418e5e29044708a3494831cbc52088231002213c4f98a4593b61a248e988d4947f235451f8a350b3e269c0928a451046200442789f3028a285420b9556948b167c520c03f008215c435189d4947f167c4d381250b8627fc52b88d5142a27cc515c84f24c2385a50ac145106127fe392968711a927ae31683dd0a6e20124e6d2172b9925c62bb900888f316fc23c48fb866e1b5a447c03b00824c7a317c041007a13ac27a84bf093e27ca30bc03f007a5b6a092c617024a27fc3178a410a4a1eb630f87048c2f18bc1bd8a40824b04940c8861711f60b5c01f803d139a128435394170f5a0be241dc03b008200f475a81b91f09185e3178a4106f220ec51586170a56285241dc62f148255044b8803b007e38f2092c62f14820dcc30f89cd107655049d0812512e2317c3058a2a907718bc520827506e600ec020803d11f620ec4b880c50a5a4b2472b8eb5298e4d8a41dc62f1482273425086a7282e1fec3f1803b0082109422886072aca28fa092c62f14820dcc728803b008255044b8842508a21f7440887e10ff2223c4ce95d90cde05c47c388190e3e04941368a3f148a20ec4f54e518c5e2904aa08971007600fc8f58a2b1c7b28744e64c5f85be4a4a4cec4a1282d18be447803f008200f43178971139a1a7c62f8a2b062e23ec967886f0e971fe43d594170d020be2317c62f133a18343a587e310e238f2724c60d06a221c43f1874a8f5300fc01e86a129960b5c3d447e78c12159c98786708e9700ec02095e48c5f00ec020874b12e2183431787e713fd00863f180208c5f273421c874b12e218343178a3f0c7a00fc020803d0d3e0d44438886f17da1fe43d58573098228ac34082f911f611eca7f91f08e971d2c4e6869f0942505c3fc96249c8b1a7c25094170ff61f8c466c03b0082183498f4671807e010434e85728c5f18bc4b889cd24ea21bc3fc862f12e219c44ff8041007a1a7c260849d1d462852317c8cd139a18bc3a5d1bf13fd18be250941720fe010401f8c5f145619c44b886470c5e0644b7586a10e9623ea338c6470c5e0644302803b0082109422887dd0fc620444388ecd0ce21a8428388fb02e2563a71ec351119b1a7c4e6462f8c5e28fa3f3c4250de6496c228462f8c0a2334abc84b5148911fe35c83dd0c5e14c421484a30fce11c200dc01b08fd38de00d971e867b006c19e47b380361eca2d1c01b0b4538b600d96269c53006cab74e278036546a451c01b1145387e00d97129c3b006cace4e158036471a0a1c01b0285384600d962c9c1b006cb3e4e0b80365cca422c01b1089381e00d96e49c07006c9464e018036499a6ffc01b2c2137f600d91da9bf7006cacd4df980365b42092c01b024937ce00d96849bd7006cac2418f8036063a6edc01b286d374600d959e8137006c04d4dcf8036568a6e6c01b2589372e00d9542862f006c18b4dbf803651526dec01b25a1061600d81849b77006c9544db58036514a6d6c01b28cd369600d93f69b3f006c9cb4d8f803647526c6c01b267d28ee00d8a3a90af006c42b4c8180363202516c01b14591fa600d87e88ee3006c3b847b780361eda6c5c01b25ad20b600d882c90c7) (ReplayFast.packedGroup 6 0x91c17987b0802b075c998400d80f212dc0068015115d343e20084670021337674d8f012216441c8808f6507fe088e23782229907460c762844922cd086638f86a904321c7c35481b7260931aebc7846d08ce3c6262fc40707820ef22d7c26f0b5d0f5e1eb8470985b128c7c1971c97531c8c5d447978d5a156c9ff42ff8ab2186c2ff42258d5a0bfa111c0e10021018649f876b0eaa1e5c112822300c24eba5fcc109081a03725d3c255007a05549d64b418a5e12ccadf81bb075a116a13fc27f051e11da575c03d29311646104859100b2106c2bb827d1ade537a08ac1152b5d29ae082948489df133c08284ee94af05b427f491d85ae1a8448e467186fe19c2522d07721f60bcc7bd4a418a66219251fcee1201e0ab480b46fd8bce1bf251ad5ad1c0d28c607c808a93af275c56e4a2b945639540788e4c945703b40748f3c942b015c02c8332941f16845f24a0380b209740454a018d46473caec49ff8c4e1adc7b949f3965e14cc59449ef8d461a9c5a049d7ad8e2b2a4eac6a30ad927465cd82a5854a2d4a4d4cfe51fee269e3268ffe934340fc73d94f51dc92676b4886ce9333506456e498ba5fa31ac64949858aca102c2d8497586e619624b6d06d21de0bcc7b6495f8d5a0d0c368493d87121c6249ac2d706a520d621e8e2c8f3700d401884b28b5f18ac3a043e187823b7c99142398d4e0b5cb6140178b1216bc41a87d50f360f8400b823892433f442248e689237396c2248f8c922f39ec81f844920992456316862e91fb598c59948ef8a66324239bc2732a5d00260058009000e001439b938691db00ec075922281bb054406e48e781da538a46ac5252361050e2548142915f534422493cc912f01641048dd0912715643558698907f5e2441f4891866e08cc2ed483faae21ad40c58acd107e2ba41b98890907f1ad455a81710d6e2b0c3368679107e280c549887b0b0e21a456b881109ea14a44218507154a10842a391ed122d224632c8ad6911f186c9c7488d85ba0c42445c16929f922261c2870c910b16d435586d090ab354c2db83d50d9e13ac26944e1879a1d5ca9e84e08fff1ffc28084630a6a320c6588aeb10aa331c631852b00ce5c4242ad7890322318c34f919110aa0df431b826f0cfa07ccb7b8bf90c1a0bec750485ba58657d242acc63028a221496e95f48fff21543ff885b195e1c7cb438ad690b721543ff87252d0e1c542f28ba715d1215642d8854910b05c466e485bacf218ecb4395790ffe216c2988725183d216e1c6872518ea32b4bc481450c0a4fcc0c887db167121563ff8ad70e4e2b9c302872511521c64552837d071214c40c88ac3257213d495e8a6a8cff0dfc33f47a58f4a52bcb40483f884a509c76647ff8c7e59e489e87070ffe20fc39095b6907f44f431f96790ffe1c7c56d483b8ce65baa3ffd13d0c7e59e4a1793d106fa1c8c3928ad914fa231446385c08fe70dfc2e047e186f620623efc2572c711efe0d881e08f5f1844394923a8e9753bc04793c28b774724a77423b847616ec6cc46bb84ee02ec0be87be8d67185491d4671873e34ac2b446258c82590c93c823d028628ec21d919482871904b2181428c1f0dacac7827505be1acc30d822f2bc5170633e826f0db6181431582c90de621c443488752452207c41391d90f9654cc15c96712ba6588c1cf839b01ce119412486ba8b1f0cc40ef832c8ad7183c2df866485f71b7cb8a4133807600fc020803d1e9e393c22a8f4a824b26a48994021826600842c740c389ea1f7a010c12505f6030c010803f0b82167c31286710d6a15ac92b887f0e962fb4ad2896c8ad719c431686b5004215ac4ac874b8e5e5c3a2b5c0411b024a7c4b68999126a14a42b546718e5e0084b87872712f9189617d80c30c49170617d80c30b82189651886090d3a19c441587fd133a27422e0c2fb01861cbc2e08617a8064a922e0c02112da182434e867110561ff44ce89588187008435586250a52030c3a586170b8216fc3f046178076274434f899d0ffe0c5c06287af11fa3a9430b836f12791f863978f6f016a20b436b474b8fbe2242061c4eb09ea1d2c397807b0b7e030cbb58889112e4674445474b808200f44e889ef046a1fdc9ad88112c962682061c4fb09fa14a439780b5254a097c9dc80c3011518964ba88850e5e01ec2df88e1097e08b43db42fb824a1a0c3028625004200fc01e874b0d424ea43f3887110de21a44e4881f0f56466c35582fb066e1f842cf95d28fc31b5436884f50e4a26c41df89d88e971a0c473895911120c5c3f389c88d071a7c4ce907f2dd518be1c0924d10f646d439d85870ce6216a2c7c133024a163c4dc88890a4218bc4ec86b50c5a1d2c39789d10c0a1f8435088e71c22246c37983810d051f86302862d0d6a2224666975f06fa246c6ed88ae8e971484375c03b007a3b147c881b9226918be092872511525adc4c2959713620fec48a458f826618bc2c745b98912346a2c7c69f008200f42c792cf10de1fe411a9417185a13ac24e85b92de6019c37592bd11dd1bae2908ea3285a15bc711942112be39244c5458f8d3e010401e86eb185a1fe42c746eb8d3e4b3c43787f9282e1274375888d11de0db44eb46ebac565aa4476462f8d3e163c01f803d0e9516e649489210a4213d4a10958329fe15ba2c7c86f259d160e1bf929a8adf)) (q (ReplayFast.packedGroup 6 0x267298f2f1eba3a3c803800912dd226644c864d116e542402780071cce1d3c7cc48b7880e0e5c7d048999e5e542402780071cc21d3c7cb47b19c8e3ba490287b11cea4edc7ed47b19e62394c7c18fa9009e04147b7880b0ed61d4c09388b71cd652d47c242239ca60e34a7488990f62036c1118e71072e33723d8cf310f6122667238ee911322cac7988fa9201a2f8c02788b71cd6317c7c2447f86de0dd41be93c523c2191c27581eb14ae05b40db907503fa418c169905b20d2145c23f48519ca60dbc1ba87492bd61c741be93c50dca0a04112831919ce580c21c850b038607ac5a188509ccb339c169906899cf0894a8180312b7d0f6e14783da95bf191c7ff837f13a1092e759824b20ba093c857496fa446202c3bb8753294602c473247b1918e01aa112c2251f0d169e4b78f4322110ef67d6904682934f1435e86cb0d8e478437286471c5a222c20c903b09fe1104310814902ca412444787c11a0e00bc01a84312ce60b4c11f8d811ea21c74723847b01b2339c1de87b10b4e28fc86f8f1d055a428a51fc48d1541169e2d385ab15bd1ec67279508877b391c7a88d810f6228fc7a483bca0931b941408453038540ee20c953d0796223c1d582809f47059483b4cf381023e1a5a1d5eb201a2f8c15293671a7240ea595ccf320822d0c8248fa309a22caa843c35f0e3940a61338a309ca339448144f399e7240a2111cf2f21ba3d7477c8e8f219e088c7d95085a6164e4c18c8330a0ff097c9c9831906592f8e60e848917c541ee2f385f9053d41de37294eca0e717ac90f506d8bca5b4a798ced51e610fe620a83f885030a049074e6d82ca39b2673c7130dca339c0f050258c42117223fd02508fe1814428506b9ade44ea812c851209e181481250698bd65902831c08900ea382c0eb9450a0c30e343e4505b8c8e40344e8904f859219c2819cf392065410e1649606a07b102c20291569ed3054c7b44f399e7243c281dc5a1195d3da60ac8f689e873d0cb2f503982a605647b25037841a0cb2778d033206e3bc27a1c64d1e8540de1cb839521f140461799108a00b070c7b1c28d03893cf60a2900496872d0c79e4edd9ec63b7245bcf37116e4042770d0491dc211bc82050079eba42ac179906096874084179900688ff2c6c5a18b3308fe2cb2812c19117122dac23f8b929ddf014c028804d1ddd400601690009ca700f4020803b1ca53e1ea8193931f0d40660bd8229006d402e1bf82a49c8f391c8055013a2de0ffc8b14f398726444a72ec0531cb93cc67988f2d029e3ce2806c6472d5d3d0e1ca839721f92266805920511323ba2759c24b1e853a367598e8c9f3b01440278f9c9c8f03bc723500b9c8e03cc0758e749c9f00f401f803b1c9d401601795e68f1311f420a878880c30bcc030457f880215fa7a7cf4f049a095484350018062065a7ffca9114d229f456d8fb18c0e4ae2122c251048a402a7d7d4912af252ba7d0cfa121513ea67cf864d1f513eb680c864d209d3dbe0a7951d273e4012769c04f1da539467b790f09133394444c47898c860fde240847d086e0fda035c0f103da1e1c3c4880b00d615fa7a8c04f1ea13ad60778eb49dd33ba479e4e7f9cfe3ad27b1c397072a3d8a7d2d45127a23e9276ac1531da93e9671184e89cff03cc73f4eb78182022a125c2530496094447c906a9d673adc3268eb29f4319348814f85a07a193481d4f2f9f0a3cba7a1c8f91e853e1e2af869891f323e46c04f85880e103c8654f43849a09548314ee99e6e19347a14e519ca219347744f699eae19347b44f83a02219348124f6f872e42d27adc187006d3d662028e4c9133481444c8fa29ea3014c0288fac9da701440268ed2941f283c5f14f4fa0d2093c8874f4b80b209640454e6ba64e39aa7a4d205081e1004a5890429e8f093c124905a9e77028c0ee81969e6305540a9814b1f41240e48191dc9e3f3afca808f1e94630154518464f9fca3a5432790cc9e5f437c20590c29d3b409c81f8d991fba41340aa80ca9d333a740328e989e2351443984f0f9e1e461c20291709e1f103c20091789e1b437c12a90aa9e173bfc3bd8e949e03124c2478bb49c8f391c07480f11d1d391e73780ed202d38fe7238f0101da039c71f4f019cea03847704e4781d203c40718e469dbb3b747ab4ef1a1560e4c85d4ee9a02e406c7cf840f11313b9e68d875e9dbf3ebc1c98fb09dbb0e4c7ac4ed582b205347974ecb80aa03d40454eb5a69a3b7477c465783f207ec04546558cae173432a4ea5a16240741c990be9d4717a42fd845c9d430b0c4fa4e91a21a0e5c8264e5782a6395a73fc0e51dc139c67dc83971f45104e02d8413011539b637293e527d939760268ed48257054c90e812a9caf055c0a58fa49cab05340ad8f3080cb014c03242a38546051a469c76711a539467a188991f511f4630992ac8e93186c1e1c6ab2395002e0a993830e921dac00587d1078527ce4f98b3e9c9b013c01e87391c934c34a3b84fe9c7b191c3984e2d82da53f2708c1ad053d381e37285f10bd21b8c39886c70cc9032e20380ca8ebb179c2fb845a86270c4c3ae4deb8dca0e3a6ccc05300a240326c0cd811b32094c12290929b3336048448249215d3606123825504a2423a695c1651c4d346e12a964c915f136ca75401188de00423d8ce6d1c9a39747388e6b0296) (q (ReplayFast.packedGroup 6 0x97c29f804506de460c6418c6b17762d2c95c8b029e8f3ec4635916d22fe3cbe2378f1a9dc300247ed853f1e912cae00487150bde44f443c83f90e320df437286471656070c0e08f2f09f600842958fe92d0e3f341438fa310da0dbc06f835f20aa1b34823831f044b3ec46358ee11f1a461c0a98f4704494156436837d1e6239467d88c6b1dc207b472887849f632a245318a751f622aa27f4cb2b00121c542f78fe90d9a35247d689a92d0e3e8ca4593e702a63cca7f4cb2b1e5e002438a85ef0bea179436890431f4641547328009227a008438a887907f217d42f2829d04c611fc7f45055a5d60a72821c0092d0d3fa67a88f311fd13cbe00486472f0e478479793ab264201f2797cb2b001221e4b43896f0382070c1bd852f0a023cba595c0090e32191c595853f03f63f3482190498d9a3d22823d14111bd410e32380090e322cac0fd8fcd0a7e1c5427d8879002a05b42fa85e5227a0fe43688d9f2306320c635829d12ae098c32b4fcd89fa13ec7e6503d9b7e47da81dc8932ba940de0b784fea027038c0748e4a896701aca84822520250d26362951305fa2734259834900521eda819c6ab0c324e3c90b93d30da140c64d48d49288e3e5280cc4590c3a416422e8431079d40461c990b09fd3091474682cb072e3a7c88280cb1fd13a367469090848b40fc73d901d1fba09140654e9d9d3a39ea640c6870d2a1a4c6404fff8c420a7a7ebcfd71f6e19347e84eb5818a070a73fceb51cfd3f9e35493049fb7002452b8219083a3f662978f489f9b01f403982d29f7303f403e4fad9d2a3b243268ebe9f2b3d847ca864d1f193e869d584fe9f3305a4afd83d3228200cc449830102613e5e35683070da13d267a491829f0b1aa47b7c37913993d26874864d23193d0ebb190ec9e5f391c78fcf8d1fee4edc75f4f1d859254ca77cc96f1cc93ace8f096749d1b01447298e95219a42c47f28247019539be1bd852e9cd742048088f8a9ccf03e403e4e659d224382730cf45072e3daa72ec7711bfe1b4450183309ca34b8c78f4d49a0aa407268dd03108f9339ea2689690901164e2c9833099bb1a5c1984739809e00f439c930d2945317e80d8fd91cde346c3a994e2936711649ea842f083226cc1d4847a9687076ca6749039fc23d744818ef891c717b44714adfaaee0c0a45bc459005e10d48f34899809e3f3200fc01f1df10c0e2f385f708ad002618180c500111e2613985d085ff36fc90640a184460bfa004c30300121b9432386c70e4a1b2c35e91e1278a5e1c3c481a1035a22643898b4302d2389c35e847b0bd617dc050843705a6273490b919f006d2266392871f0376068432392cd247e05223c4c7252f0e191c8f093c50e3e1af436586c70606002437288b70e2622643a48b2b18be2b7c16986e52f460474a6984810f1217ac9d18d792c06467c18c4adf86061c9400486cb0e3e191c36386bd116e2cac9e28adf00120c0c39286cb0e3e1b1c35e838d116d317e00483030e4a1b2c38f864723c21b1c35e88b716564f1462f8cdd05a61c9438986c7278a1b9435e88990e921b2cbd18e6d295e42149d1848099bb55e462fc00906061c94365871f0c8e1b1c35e88b716564f145a1d49116862b7e91f8ade96870784736923f2f452cae8f0838d2ce922de9e286470e3a514491f954d116e40cc0a48b4303162caa5a1c64726662cae82189d0916f4f1438e847f1c5a40dc9859502913354f4111937486071c9432391e1278a0b4c323800923c24f1445b871d113205a471386c72ce61af436586e520f60a6473689cd0606089ca354adf9ca225be54884891541226632391e1278a0b4c004864723c24f1445b896f113207048df86210d7a1b9483d8e792cf22d9a4b7c6c715be0024365871f12de07040e5852f0302533c8f093c50c8e0b4c3a4908505312b7e00486c70d961c7c4b781c1039614bc0c0850f0316191c8f093c5116e1b94abb84192a7a0a54447923704fa2b7c728496f8c8e47849e288b702da59e40fe48b785a641b244cc621278a4784716845b05a641ca004c0090d8e226414681bf1b81226639293c523c20024323837505a6215a1afc04f1cb90896035903d2a11088e20c95d080131c940044071808200ec74640098012069c03840a988320eb43e040718446002435e822500e206ac22c4071a3c21c741af86210dca02a432393c505a6047420c84ff00e206ac8df906b227625a401a906920320f3a3d8c401081e4352112c1ab2771088e004871f04460df41af838d06ea3ffa111d1e10c8e4f1416986e50d7a1b2c363871d27a217942fa829d044a1064a9e84ff0452390c0b2833280131af400481b30f621c4c31f8643292207947d193c50445214686d839722111ec638e8009071a03141be871f06ea0dbc7ff45a78592436a0a4c52f0b4e0ef2004d3c50d7a1b2c36391e10dca191c00485e50bea1c4c169829d029208963a482250d2e0cb423fc2091a91088e36587c882934f1431f87130d96106427f81650f91002635e86c702921d249e291e10dca191c004862108b610cc1ba8e6480131af438e8e6d0d8e05249e2871f23c21b943238375139a2144169871f0e3a11fc0e1852f0a021b2c7988e5306ea1b1c3a486bd23c241a41258e472d5612bc111944d0f6222641c680d5011a00241cb8f651f723a6c7f381050e9d) (ReplayFast.packedGroup 6 0xbcafd84f71c520fd41c882410afe3b8478082c91f6a3e860a58e4c8723452486d839122113e7e0a2821901ca07a210cc64704320e343984f91abaa341c25584e8829344ec07e814884330eac10c8efa9ecf4504a7f84e8875703940e141cf9f164ca47e7414987565752072c0e5039e05240ee97909dc70734793918b08da460a072c18101c939de68384e8839b3b147c88f27039a3f4a4d0cfa11f2d16ee7718f411f4e39dc0e6c5bb1081039627c84f70292039402b81cd09ba069c080808b1fb63d9c4d08c831f3d3f6e8288f9f0882320c7ec85c528153e7e6358fa11e7903960ce81a703460524749905101ca460c793918b1d8a53fc64194f29d2713142208e929ebf1a2469384e89e7b43ac9e58f0a9d270b247494ea583b612ee25d8ea491f33edc9948f6083cf404485f414983ce07740e78efb28a21c74b6b94910bca17cc22e86c70e3e05220f3c19d03cd01b623e826b00d9079e0c086bd03cd09ae2fb85ef0901079e0f3864704d5092e47c824a84d70e347d141e78d7a13e436384f7034e04040f3805709b6022c7f486e502fe3cf4039817b02fa006c01b8699042208341354f379e62484480d8f9f1e6e3d6480a4efb8c8e3f8a749ce931f6a3bec7af8fdb10813a6674c88409fd3191c7d14e99807a1dcc3bb92e305960e5c9588e989fc71af47d14fdbaa9e1dca7e6d6e10ee53eee25d901c9a1f3d147728fab20a6413468790449f633bec86d90d108d23b9a4d9d5e9277217a44d94fa3a3621cc27d0d449072e1dec74f4f979dca1dec73d4f8f86f21cc23d8c7b10f193b9e8568efb1ebe436c873804d269600f47734f8da1c2119c86b4f83a30a470c8754f2f9e5e41a4bb24f699e521dec7634f67a0b2106480c953c81cb460c7c88f2722ea43a47e9918b01ca343a7a5cf6920713d1e0e1816d0a86527a799d24f24aa34ea797d069053a17d423d4b998aba156c2fb85ef173123ae4758ff49ddf3e0c810432783ca0c9c0f04ee19ebe19347c74b2b82b205347dd48eb9fc619347fc43a582a63d9a1a4cb0b0b422c32116c43b29cd03f6116888e802b4fc43294009801221e40048647002a05a482195ab01fa0e941a443f99e5e45b21d2cfcd1f410d26004904301fa0054ad5864706921c542f786e5037a17d42f282a1074a544c9e943a58e2a097c23f93ab0bde1b9489e83a5139a5dd436843498c8e002400a904301fa3e8cad587150bde17cc2fa85e502d21b9407f8fb12582145c1a488ea81fb005407e81bb002a002407e9043035a524489e83f91dc103f600487150bea179400a80fd037a0a7a07ec0151656002407e87149dc300247994b2b80121c542f985e508ba2caa736cf972066573401983ce96572cac00480151cda05a420e8f8c9cdb2cac00487150be6145c2f295750a963f62595c0150332002438a8015208656ac2f785f302d21b9428b8b2b1fb613ec0fd83491dc21b0450189cd19ba273a185d2e30c9d03f60d1906c80bb107427f4015801221e47a5805d01fa059400480150e324fb4019830b1686524489e83f90dca1c542f793e91cda1b141958f471dde3e5473f8d491b0200f40a984b29e8f06fc144906f213243d47ba82011fd903f60048f470c8e01747e6864700ba3d1c07e93c69f9b13f407e82d304ca23aa7a5c0091e8e00543238fa29e8f0054004887900ba524489e83f920863d1c0d48f329e8f0054004887900ba524473f87150bca44f41fc871906fa410c79981bf1e8e31ac55489f5066e1b34aa590309e8f1aa437f4f3390f2152c6cfcc6b1541005602e80c500ba03ec3238015277a002402e81b520920052635cc6b2f265e3a475c4fb1f9a3d2c1d2c68b06610056821805d01f659d40da81b300121c6443c821909f60e941be801511d64c2c7a348eb80ba03ec0b69043036a066c00487150be617d443c8719002a59d427d83a503660d9c9ee868b0d2e0bb43688d9f076a460c63588ad017600da050c0a111d53b260d589f49ca303ac07690e081b754f4111828127b5017602e80db261538b673d8449207d17068b584491d91036e1ba805d80ba191c004871527be106406d9321280613fa1afc6052a765baa06dc0090e2a17d42f2829f00121c5402e93df06be4ee406d852923c1036e43c968701b50d7e00487190b82017438a93b903560d7a2e0c6e502ca4fb40198119022e40ea1afc009227a21e41fc835f00ba1c549dc8b2b0e320df40f08ec10a520dbc4628a7d0b822b6a595c5f30bca2cac716845a965714fc9dc405d80121c6402e8f3313f2191c43c8fe90e2a17942fa90431f622d0c2f7913d07f20df437293ab264213fc0d5852b0a420a8412f8b2b208e400411883c30d9a3cc471f8e50a08f002449e49a1a09a26848294b2ba5d62caa7f4c00900ba3ccc38a85f50bca191c7d18fb181fe0b4c0ce93b09f474eac9908f8d8a9613fa799cf8d0012017438a85f50bca3cca7c6c0092f193cce0d5829e96571064a9e86ab208e1b42112c153029a3cca02ec009227a21e41fc871916561aa435586c50d8254f47d18f8d03820dbc143968710da38fc729837d1ca20174798832b04493dae0a981591ed53e360048b2b0d823e8c3628d491f5a26a4a4581531ed23e327d1c0090e2a17cc89e887907f22cac34486ab2a7a1aa4af5851b0d821c641be8647002a3b8407f82d3278a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ac09985230882033c21786212eb501860388523035606fc0de8619015216d42e286c10d9a1b1c27c841d0c8e0184125805709b61374045851302021f3405296971c75029626d88af08ee290c052864506010b1eb4b9185147e3e4c8758ec722ee3ff402985c08497110436686c704963cc4261904d203a3d148138e7b1fba3eac4738251009e1d4c0658769207e53244b8424b88820b1c9ef8e530d9a1b1c067ce47098a092c38a80cf2d2e43aa163c6cd0d8e15dc0998e47098a12cc74880cf947e3cc446382c72a11018603881bf0c3202a42e2856108821b0427c841d085e116c2bb83c700c2015c26e808b08f611f406785f108ed01862318071037e06f405486cd0d8e15fc3fa8f45204e39ec80480611f551fd605484f9083a015404580cf0fea01c40df8f2e8feb015403881bf1c8e06ac05486c10d8e131426c88a31ac250546a247cd8fea1c622bfc9a11e1502a603881b7015215fc6a447b182a605647ab464d99e214ba2e0c1530596065a2bfc0a90afe3e0c26e8071037a13dc26287cd037e3c3c7ca8153007a391c3d885c10c9a3e3486b805303da54243c185a92a1917068c391790b820f2c0f683a30f061f54a8f464d8c9a0e54748832122951f367c18441037e1ec67878f9502a63eb472387cd114a43847c687b08f9b461c3e69178914b094c3268d9d22e115fe03881ab0afd226622a94fe8aff02a42bf47398f061e1498692e326f604da2bfc0710afe06fc7d646f9a37239ba2bfcd49098a26a46e48fd689d354543b940a980e206dc054814500e206ac05488a508a70e340f1428185022102125ce4704963ecc7f08e8f1eba0414a428281a5d2538a125c3971ce23d9474d8fcd14d5083e0849484815322943728071037e391c0d581bd0d7a1b2c37d80a909b61374457938b225651446c0852f059211047788a3f041e130c7778ee91b32055462f420f9e962262054c8a50dca01c40df8e47035606f435e86cb0df613e427b84c50e721c4c10784e9095214bc22088eb0afe28fc12583750151092e79888990df102a61258453050202a244cc8c5113115fe7988e470afe39c416588f91dd241047ac904a8aff3c342bf48f99e6239c41cb8e991ec923ae2178a80841f229403886fb0d961af40de81bf03561ce438984d9071623ac107852e91d7136402d88e8841f136402d86e50c42083c5218d6f0502116c9ed8f908e733cc472384f909ee44aca2893d10e3a14bc9ef82c91de23e940548e231e6e28fc1de8edf1dba360439c48e9831237e2468d31708f922de46e973911a1229603886fb1c792266463950890a337fc19747f58dca22ba380c0f112891bf63138d5481cb1004072464383ae38da05bc0eb016d187631e94808b4f14d4380452783b2149a2b7c1531ca9144e21896ca893718f4789447f89ea508223cc72f08f110de0b08d7e81fb171407e43bd84ae11fa174c43705d10c0650a88e8852f182cb1a4285810e5cba0c2c61b0309065e074849a81cb03b43fa40db8bfa3732055cc2509122faa038c285015601c40d7968c80e3191c05581af01b61cc470386bd0d8e06e44988e4700e237041de89cd061a0c0414b8f4f0dfa0e2a06dc0ab1c0e087c7c240ab832e02ac0d386470d8e039405581b306f61cc406d83bd0a2623ac7d7846303660ef47a58e4d16563b9a289c96f10a1065e05581b32d19036e06280ab81ca065c06d84a923761454055819d1df102ae25495972f16144c28a80ab0bee1b9c35e88a281b7036cbc644e188fa01b4240805b1b95036e1b784e11c0e191c35e86c7032e03941bd87311b82514432180db06ea15bc08e8f3b19cd15be27c86c70e92381c7a381c3090211f40fe906909b233ca270c19701ca25bc2d34197832e1884969419789f203940cb81fd08b24f5427086ad0d56531467444e189c21b4422c93d5204a1884b1444e18d7a03940cb94f715be3a8c27b88b7204a10c423b8e92832f3a8c27b88b727722b7c072864709c2070c2b781970d823d220cbc0e515be13dc45b8ea3038604741b781968adf1af4398811d210e065a270c0e50d52187422e837312d2070a259d06511f22294858447780ae136c451429789b6273a072c0e5050b1b2c824421988c60732072c21903665a3410c81b9043239b407a80550366039432384f709f21af4363808b0482226414282971f4603f41de8dc11c9a381ca4884e128a211dc2b781df096539b610c81b301ca078473f84dd0d8e0ef44758f4b05923ec2735c37b0e61393607780f121b52cae1cb910f0c9a442244cc0c504311be67748e4d1f5115fe7d98f5d219e3d6486f4219843206bc73580e51bba1be444c90511c8e3f6410c841d0afe2cac7b381ed0f0a4b8c7628ffb1906538a44cc219035e08643638e6b0df20ef47238dc10c8e381c39886bd09ee27347cc830d060215bc7a7838b09b61bf626c84b38966014c44c44b3965612ca37cc6f904321bf473646f98df2086410f86e31edd1bf634386fc9cdb1b8c7c24e6b8432191c22c8ea3083251ec4988e6d0d820dd44e64931883251ec36386bd139a0c341808f8f01520e2a2bfc3751c810fd6379869f2d9d0eae23e84dd03c1086610c978c87233d7c36885c5126239da10cc647072208641bd8f10839f39ac0e74391875605b43638f9f00aa075c0e980f71df64f4438e80d92772) (ReplayFast.packedGroup 6 0x183495c40a7a36e2222036c5bf0b92167c2d192db250a260a030c06d043e018403682870bee179c00983b72eb602a42ac855b0c8e13dc74b80a70d9603547188e1b2f522f8c54084dd1b0503560d58e090a5d02a63238731014f388400983b70ab2156c343864709ee13e403e8e9704d6236c5f1406d86f601b2050c4b308b901f602a8e6680db018403e80a12aa20284053806d28a2191c398807d022246e403080f900aa118432393ab295e0b4c06a8dbd051e0dd4015843b072257340544111814e46e4050864700c201f407c8461295e0b4c06a828f06ea03f4017843b1c825754054c1e703850286053806d28a2191c3988463098a11f426e80a1034e06ac0d181cc8143029c8dc80a700da5144030807d08c2191c398847d09ba118c262828d1c7e0c0422081491f2e06f4112828080db01f405380610c8e02a4398871300da0a3c42c406d8c8e029c03e80a90e621b9438986bd00c21184050879f289a1204036828d139a14bc1ae944f038502a643c813281431ab439887130dca138203ec0a700c2191c05080f905a60a1c120825904ca099c146836f00fa06ac0d1819d030227e42938e4f1e623c4471a824504fe22847a88f0f2a1101f605380a90c8e3c4403080a101f20b4c12c93ab2642015403e868b250502a60308647014e028407c82d304ce099412c828703be075c8dc8375051e223c7c880a90a5e4014ae68111066102a6217975a8143029c23e84dd014223440ce81e88143029c23e83eb00b608640d381ab034606740be817b006e38fc053847d07e2136426e84630c8e13144d994ff1ca616ec77186bd0e621b2c363871307161b9476a82110426083476980a1039e3d3cb1b8a0f0151086605383ab036e06cc05383ab035e11f426e8647098a0864abc873084bb10d406c413386de0e3a053c13300c2029c161862b12de0972099d1bf0266029c0a4446182da4b020a4c0610c8e4c84960828f22760a341ba836f0bf617cc21884592baa1aac5b389cd200904ce0a481bd06de018414386c7111e04cc0538adb14fa34e456a425d80e22b6a0a4c523037e06ac0db80a7088201844368149227a1c549ef8e231b3d0526262825d2d2e13748298ffd1faa372476340a78292118403080f900aa191c2628287275603646de828f06ea0dbc017802b02fa029cafd95cd1c12079c80281d303ae073c806900b148911860a480610c8e0a1c146837506de118423d86bd0e621b2c36393db0dca54f44e684c3054a40341c6837f1489130e7a791091e363aec840918122be3e2c02680e1081605541798aea88f70dbc1ba828d058613148c18ec51e4e051478082a5201a023c7e99569067602c4974813882930184323814901f20364169828f01fa00bc21a95d52eb50526030864708c2130c23d81b308b210645178e29129a0522261c0610d8e13dc143913b051a223c259c4312c1911ee230847b051a018223dc459083238fc2208061098a0a3c143845d028a10c40f08f911ebe1f040d189490d9a388c7988d0f05030a040f6447782a6486a230c1b703560c2e0a281e0860319348dd88d108fa13748c18a9115b62ac4565849320a23f4ca5f922c85d312a4b5542c78c0a496467e42b3895210ccb55425d98d65a5c7b440a99e4a1dec76140718c0a54ec67e406180e201842f386930bee55dc05482018df65aac0f3d75b0a5d02a603080a91b850346604852e815301c40d5864700e20184a2c841d2b8a280c2ac85ef08c21b340de8dd51b62365c6af82011a51018603881b700c102962f485fb08b5018603881bf00e206ac03080a501521b3436381e701a2077c7dd40d180e202940de81e70986034426e805701521b3436384f9083a0404501808b04821714a058e9d1e89079e03080a501521b34363825d03be0acc12e80a90d9a1b1c03080a503be079a12ec0d1014a01c40de805701521b3436384f9083a0404501808b0b8a098ca0582c90f623a343d882c681a3034405284dd01521b1c12e42c7a00e240a12ec44105923cf2068c061014a02a436686c703be3eec0548061014a077c03881bd0d8e1b347b5844105663f94067d21b1d29029603881ab00e2018405486c10d9a1b1c27c841d04ba13140df80a51c8e06f47988f67019e394c244849101a2265471681ed2a121e14165830a81a3078402a8f6701a2034c1748e5c85031e0c3c2930d25c60a04a9287391dad0a0672d88411cd1097622080a900e206fc0de86cd0d8e1314067cf311c8e029414081ed0f061e1498692e3019e39847b040cf90823e6c4738e6880c301c40d580a90d82033c03884db00c239bc02b88e92c2d033e038806101521b1c0df84c5014a1be44b740a59d7e3f448268dc91fed0186030844101521b04363841d00e2191c0de81bf0356148c05285cb019e13743e6927304b9033e05480a500c2191c20e85cb00e206fc7238523035606f422086cd0d8e131406782819e8a39ec7ee82811f55092e1ba8318819f11047c893df1ca649cc06740a58152018403881bf0102029426e824b0d8e1b043e68523035606f4220825c8497092c23e425d858e5a5c829424b885e11ec9ef8f532a0d09167a290271f564024179932a814b02a43638071037e09740d586cd1cca06f47988263026601847c880a51f3a0912052c0a90d8e01c40df80611f224f7c0de86cd04c6)) (q (ReplayFast.packedGroup 6 0x1cc2326c60524b9191683695528c3b17b42fa866482c71afc0b194ec8c335dc485c443b8dce10e43c4843a8bd3026c90643d38992100c27843d187a60f4404494c28bb300c409845cb894610a475e45c58e9208c22e0c2e7112507360e68aee8b771ab49ff45b18d3e1a743508b208aff0c4434b88350a3115de06081008ad7189c93145098c4e5b7c284448585ae5a0a0afc7ad02bd073e53b8a7f078229ca0afc485039e38540af4527845201ea0afc527039e06040e380c1038a40ac7f5815f1f8652fc07891248a4f29f41c7837f2229057e0af8e410b46598a28fc5a30d9d144e720968a89c3093c4c244d984e600da129c2532445130e9c686d489671b9c94e44858e6244d20e7c1cf226209d491c89d688c3247458e41cf839e44d43988de70d5a44c44eb898b2cc60b7495d834104c6171c2db8cd91469073e0e78b81173e2e7457d8b8d08c21adc25190f6839f073c63c8b3d196e11ee35b8270839f11ec0e78b3e88f70e0489888bf13e51186a028b9e88771854940442f8bd617cc3334391acf2051431f9060869f2e6c1c08cb485a345dc8c78589214d0ace20e866482931074334414188321162088c01308160ffc70940d1938e284c1e0896a80db034410f806c81a313dc036947b002617dc2ac85e701a2271c50983c12eb625aa068c11109ee01b4a3d85ef0bce0184068814102921b1c3658665002601042ac828708c236147188dd31e9e35dcbd48159015a28442d8414980da0344719414180da03443d98111002613dc27c84c50036052436386cb0e4635647188dd3081609540ea836f02810756009804100be34f402781d48283156c0a08cbb069e0e420a4c06d01a21ecc0a440d180da17dc17480d083ab053c0848f4c828317bc6728141090a35aa0a4c06d0d265de4009868709f213dc068814900fa3ee46818e1b19de53d4717414980da075408840d189ee01b4a3d80d082230dbc03685590ab6018462b8cb3195a329c5cd869f0c1205244bf80b880db0dec088806d09f213dc03082d106de2e6c1bf8ccf173632cc59d82b324ba4ae2088c111119213dc27c806d059e01840888ad887b3468437685d910f61c3a088d78902210eae95f953082230dec0884391938e0b3a1c5c23d006d0d3e1a7838b07020eac96788692336476493d9351191a1ffc60f411180da0444aa283d910ee0e445108a290a3e285c1f5c6b512290f66088954507b2288451489fd03ae265a1ecc111072201b21d5cc91094232bcbca8c22872313e427b82ce8717147c167434f94520b3a088c06118ae0dec5cd8cb30292044465a42d1af160b3e16782d1011507361c28a8282234b3c434919b02220e0493d81cc84ff0fccb51406d80da551413f80612f122b6213fc06d04fe01b4030834f0e3e5a1c56c434f80c2315c5cd806d1966052634f858710d2476456c94cb02922cea13fc63b0e4656ca122c375164505261c6814881ab031c0f5966080db03540368ab081ab091406a8ecf069e01b413f839115b61a7c1c1806d1522183412280d524fa2b5c2db82e907160a2a1c8c27f00da0d3c53e8adb06022a421c5c6bd2db109fe12280d50c2610cc29191ab034e1172122c06d156209fc1b980d500da2b741228ad1259e21a48cd838b153e21dc6a58acc87171d64b9d424581aa01b456e84a109d62b6c1c58aa10d3e4b3c122886f15221fe425c83b7078215ec56a428f876e15ea13fc06d15620d3c06a806d06f62b2c36e84eb071609fc147438b83ae2b6a1aec52d19ad0d3e0368adc84331a8458f406d86de0dec036821916e6557462c43018c1a12d210cc37518d22df459381cf8d42595a036c0d5039e225406a84eb00da086413f828f17b232446098b8d0c1a1a7c43b838124fa3232147c4a1051e1a7c967886f10d21fe48cd84b9076e15ec180838124f60d3c43b8ca4869f2ed41e08c1c860359ec5a9428f97d22e74611863d10ee32bc2a9862d0d6a0a3c2b58ca8851f128435183c10c1628043e784b9069e0bec3fd427f8c2609146118b65259e0e04434919b24f609fc60f42819a96064213fc6390b6e1992122ce7d0d8e09aa10cc06d0c6608646488b8d0d3e0e0431785870cf64b9443442198a6a5a8c0eb83f3173901b606a84eb00da1b1c1228cb7184a324c34f826b09420862135c6132d41091606a84eb196e2e7c649869f09424b3c43787f909720edc2bd8cab04271544109422390d2476404ac37f2e0901b606a84f909ee02546128e7d0c7a088c03696ec844718742f583d880db01b452e85a2812b03542758cb7173e324c34f84a1012a08665f5860d06a221bc3fc84b9076e0f042bd8caa812b184c04a8cb10aa619a42df8cab0427159c3048a5910e108461f5849a83af49ac2c388691022466c42141cf89ee12a4b4496bb03025aac0df82230af641a412582f7109a48c20a4c14527e504ce2da874881ab0dbc0a4806106f62b6406a84a90dce5aec0c081bf1c125e2c0c4843d20d2085c62b8cb317ce4b2c65386ab11450356659811101aa315c0998b9a839b189465641499cd60dbc1598ec100c232cc0a48c5682674b3c1c081328293018408880d507064b3c099c8690c4a466cb7d40d5975e0dfc5d7837501a9044662b8c8f17361284088813318420fcc74441338222128461a9423259d044665a85351841035645f8b468153) (q (ReplayFast.packedGroup 6 0x179caca81e6815b06ec61a409f813e059c05683432c0102b604f80ad039e071c1838e4102a207560098d771c363564b7c8cee839f02b40e78c35013d073e0de809e815b02b40ea8d76815b28c404f9493001a004c0208559015a073c36481d51c4a364c718815b049e1594508950883ab06ec04f41cf813e06ec71940d180260edc349868d0ab21a1c13083051f0d027e0068013076e28c40e7830303aa01e660b80130ab2034404f810300f238920eaca2f039f073c0068013076e17dc2ac85e70abe15740d4845b01a236d46d041cf83aa178c36481cf1462317c0098041050e06fc5158be31a86307c11b82ba8bc730240ea41cfaf42073c0068013076e17dc34985e70401073e60497a0821f004c2ac8963136e0f044f440e5860e5ba2006c6950d0e073c00686d31c0a1cbca2c95c528e6178c38b810f28b65804188876300260edc5238de119c233ec0728dde8e2f178c343800d0da61cbc70281cf0d2a4834a3f87bd1c0a51cc04f810310ad178e343800d0da638143979473039e17e434a85e70bc60c441318cff16420a7a2f1c00d1c0a073ca3f87bd001a3814a3f8b2b0bf2073c34386d30e5e516406b8a310bce156c2af81bb1c8204c402f81032f46351c6e384171632178c38b89371bbe07b43c1930d18264e6c1218d90801b073c00694930e8e1ef261ad4930f79304e6d1939b1b5124de69782431a611d1e00681bb0a8d1c5e6b182431ac900360e787171462004c6f18de119c2003468847178e8e1c5c49b872f039e36dc5b3c265247d01e603c8d209657073c0ea47178d92153c0d4871690af004c6f180791a211c5e36480130e2e38aa0eac0131bc63444a468d4c839f073c0d181cf10ae38146b881bd06ea39040ea4857839e304c518855b0abe1b24a498307037a3904ae5815100be08dc59585e282a334540a845e380260104a848d7681af2d9c06b8d74839f215c0e78c130e5e178a5f1ca31002635d46b98c351a11178e70295c50bc638145048b8b86ea51fa518c013080e102470c4857834e06fc51741cf98261b240e7885700260edc6c28c1690af073c0d38a2e839f304c392872f035606fc42b8013076e17dc2f3975b0d2a0d1c801826527560b4c518806f0f9e2f8c0e78b8a98bf52cca5c4a2b802602b45158d751ae630d60068cd4839f02e400985590702073a60fc01319b636a46d3800d1a15215e0df83450686215a60bc0131c4a386c690800d19dd304e2a781bd0a9e30260df8bf3802638ac20480131c563884694800d19e92f8e34683211bd232025c5c0131bee344ca468d4e96eb098cbcd41d580be004c2ad855d1c4a35646c98dd31a7a1024126939f02121ddc0ea939b098a54147074b6782ba056c6b441519aea05446964b2b80a2013c6984b21ab8a0b4a575c38306fe2d724cec02d004600ac13b8e0287b7196c1ed496f92de2b6244ecd072cfd131e2738a4309c6016c4ce889c855f0abc2634adf96b20e145fe4a03881a4b845014acd84920192540cb910a6a2da23e3c5ed0f8d0e96540815907492a0681181551e810abe15582ae8ef7425485982ad1e0915be2b7877a8b27164c36a4a4589ce016c6c64a438d12138a51ad17b1f1612dc8af4a2f802634846ac948d1c490fe61fc846708da3c5a3bdce570ef60544796497392e628bc8be840b22b925ce2068a3484bb388c12e845b010625ca12ed67f04ba116a51fc46d08ce3bda51ac407081e4592517c4090822458a50ac40d092a2fcc5014a1389f213dc04543c38b6a0f0a1e3c3c727bd283e0338b26855f0abc7764a01843e2802501c40d09e1280613a861f20da41cc2ff49f9a25a133c7e244c7a1163bd2158c4c7056127ce35c8ce290db1a5c24e83dd0d72200c923886c87570e141d59704832b0e1c0ca49cd8b3e1b424e5c4c909a23f02284c4a30a11271e4e385350a66303a4e3cc170a6e31b24d9c06718a126a62a9863105f50e2eb3394db07da0e2a4d1c61308b915ae35b85330ad5268641788132e392616214842516950d5629a835492ff0e0411c472d8e5a5e92448d5fd0cde272a3e1c17105920dfcb1187bb23b248a43e1922f11220e6a4b8c4890aa2477a1aac42906a925a6b8c9670928b09bc9b645bd8d6e14cc7b943e78c820f9c2de85968f330464adf47519bfa17423a2c26f06fe3c721f9d2f509e10d561f9976906a913b637082d70d4e1d42243c69f0c1a0d4443787f910e21f8c5f6849f08460f049428cd3264612e42288487049e087427687990e8924c63dd8094922b167c1e146cf8d561b3a481c9a30f7523e6890911d099a3efa475c26f2349239e8ec837f1eaa5b8a468c59f0e9111961c0881f245209bc1649671268a1194a9948af845e2522452c69f0d3a2dd2451c84b2ba521b65c5924090b3103c9d9485197822e146014195832a50ec6ed484d893e20d2421c8bf167d1e4624f879084331a7c10c48398d56501a41ac6a70909029e1c280a70ad11ffe35b8c7486ab0e041aa870e8feb14c461047cf83ca0c840f0479f8f3e40b22fdc6930bf51f364c591368bf71a546d695948be317ac2f98660890317c42fd84808f635e04b80479fa1e60e5c85b4789942a21423bdc56f1cae3cfa3b4d01301c23b9200bc249002d1d7667e92cf156d1d6600983b70eb91ce613083328df317ac2f986648ddb16dc41c467b8e0a) (ReplayFast.packedGroup 6 0x23e44e589f88d270b2464f468d8b4e2a7a343c53515510036006899c87b700341ed443b801a10ea0b1c00d02c512ce00684b28b7700342dd4667801a50f2321c00d29d90a0e0068282854700341514591801a164213ec00d04f917fe006938c8bf7003466745f9801a585a142c00d050917de00691fa8bdf00349c045ed801a552208ec00d0239179e00688de85fb003417e45e3801a544a2c6c00d27c9157e00689ce8abb0034980455b801a485a2acc00d2411150e00685fe8a77003434c451f859218d4250870f10fe21ec914881f102654cc28285030ba6574c42c96708a1314d48eb86f089df167c47d839a89c32a145608ae8846f167c11b44c38c4e0b1a216c4c310d2466c2168abc89875bac9d4869f16390f8629d8498875717b42fa8660874b00bc01a843d0ba10cf6474959480ef099407c807684032a645308a7315162a341c28200860f259c4b287f316a10c165ae926d16950c0e1c08a7a852f0034261426780ce311211bc2330b19087e34f93fa84030b5c8f441e78d161b4a0eac6b71585073e0338aba830b14cc28441678c6a25120a8c635075504b634b88e880f31b9c03c41118e421cb2057c0af0ed1043e070874a803718ac00d40d7a4a22ddc95140d18d460a5a065c113168102e60ad88b0815b00fc27040798a460612035c5311859017e20184ee80370dfc91740178d460f82009c405002d0036009805f003601d4035800c802701e400983b70606006c02f805b00ae13d46f8810e80f3003402f801b0a7e01d4035c6932ef2295a02fc05f0036016c02b800d1b7206d43ac8d37021d017e00983b70606006c02b805b1b722394087401b80be006c6f2405f803600340358695036206d43ac805f015a003429f801b0bce1a1c365935f0dfe17ec297406b80361a1c03c86d31c0a01ac2f38e05001a17e434a80b9241a51fc14d40b98bf2179c70840ada41a365203cc01b1bca00340b58687015a15040da875900f24b042fd8da0815b00340d881b517e501e600d805f8bce00342fc81b5053d006e00d806d001a05b42f7868700be01e43688543036606dc0d787b323c207f43218b990e3a262c717407980361b2c03c8e3280bf006c00686cd0d8e25340a8879c803700340d7801b00be00340db8013076e0c0c1438559036638947188e1b19de3484bd48449096e2f0a02fc01b0d0e017c369806b9a8e197c9d5405f8036003441686870d9203fc0b5851f2755006e2fc85e700361a1c36a80d100bd006e00681af00d6006c34a8b8b062901e60db800c80d751fc2fc85e700bf0a740d9800c80371b2495e800d0bf2179ca3293b4801b01e4699806b1bca003400d8079025a01ac34a81a50376017c18889d304be28b46a180f91426065c09680791b05017e00d806b0376365200dc079025a4b640358c2f001a032c3638013076e17e42f3855b0abe361400d81c5039635446e38d93074a36ac02f8cea8037006c03c812d00d64b642fc88248037087c00d852f0d2a1a1c349855f0aba36d4aca401b801a032c03c812d00d614f439280b9067a02b406b8289038e006c1c783831bb1035e34a83111c82360a056c1c5039635446c14079801a1b2c719807900d602b203cc06b025a1a540b391f70512072c096806b0d2a059c8fb82890eb2035c03585e70d0e003436586ff025a1a540b391f7051201e4088903680f301ac03a807881af0034365812d00d61a540b391f705121a1c0b784fb01ad059e096806b29521ef400686cd0d9617bc2f3866116ce04b20a8c5ef0ab2179c2ad86870cce2dd4368412d801a032c03586cb2f450446297806b2f1601e2065c06b1bd901e62af855d0a5e36d40e0406b8ab61574006806d171e032c3638111025a1b2c03581b902a20a1c03c81a302cd065e72094e52af5059e0098d771c36374c7a78cef1ab20564224819680d704b4065800d0d8e1b2c03c855b0aba01b45c78151050e004c02083b71aee386c1d28f4f00d504b600680cb0d9601e4a3640cb9c6601e60de807880db13d4036407980f2003400983b70bee1a4c2f3868701961b4429e8200819701e400686c7025a06ac06540d780fa035a096c5ef0ab2179c2ad92d904c6199cbcd40cb80f2003436380cb0ab61574096806d171e05440098d7b1c42365c6948d5f1baa093446994c8825b032c00686c7083a1a1c27e807d037e035e0098e211c723414a7a8cf4819701e400686c728c101e60d58078813f01b481b4079801a1b3406886cb0ab6157403c806d171e366c0df8a091a8608dc00980411af638846948d5f19ea054c0654079801a1b3436585ef0bce1984068816f00260edc2fb86930ab2156c2ae868709ea13ec67c8b8f1732146c05c8e39138e370c6a1807d12a231ac46d8c26801b01e46f2800d034a035a03cc00d0346035a006c0d7013e3814006869500f24834a3f8c2f11ea006c534407981ae00340d58013076e28c4181807881af04b46f2809f02ce04b406b828d03a9059e04f97a3013e38142fc85e717160a7409681b9145d05466a18b18825b027c0b38151039e06ec70286870da6197ca3982671b2a04b46f48a2c839f054404f97a282cf054404f97a30d0e027c3698e050cbe0b0c34a920d28fe30bc2cf800d043e15642ad8b3716722c7c59d8b3d0d46407a0a8c687013e1b4c37d800d00260edc2fb86930d2a)))) (q (q (ReplayFast.packedGroup 6 0x13d429e858f01ae06ec0e695cd006657ec0158e41071e1e242f18a390401035e275853d09ea13f429485210b1e035c0e6c71900120df45368a8301522a5206bc1cd0c0a035c3bf869f06a221bc3fc97370eb22a1a06bc0d7226e5d64102973e81af06ac0df8cfd040a10b48298f931ffa3b1c06b8476840b21a48cd886f0ff25d6434f9737060608120e6c38f039a2bbc2bb91528b1f1abc0de95ab25764fcc6f5858e8d5f0dd4985458f86860b7435686af0c860e3c19883bd0e2915de2bb8ac48607467435b8303249d15de2998ace8abb18343048bee8183030439786b28183147c27d84fd059e1cbc28f84fd0aba19a42e485a30d9a2eac3e38615018215dcb64829d06ea092c9c9858e8ed355ec3ef92ba8abb147c27e84fb09ea1cbc29082cf0ab90fde31e83f68ec71a2c19646af8d5a190c9f9455d83fe19a436086cd0c861abc172855d06621e6c37646af83fe19a436086430d9a1724aa2838f0f9101ae1ee806a8d271f7c19845a7aa6a169c2998a9c8bbb185433045bd9af25d4c01b45b9ad8a078a28fc30507e31cbc2a643058bbe0262085c7f3009a1d1204cc10b0a4214a4295889501321ecc1828ca31726327c349826f17be0e043038627189e16e4637814509ce0f54a7f851f19360fc40998c1912e2325a28fc4470a3e4cf22dcc3810d6e493c799887b0b3e213447e451f8b3e1d2464b43c382e24742182c7b30132042c294852b060a33245fd8c65175a0e0428f8c85028a139ca7f826f17f6147c64284a11496293c2dc8c332d4614d42ee88171a6a19dc35a8cbd14b2330c30083c28b73051427383d517f610941f88cc311d64cf4305859f0e9232f228fc6350b790c1618287b3013214ac08585290a3e12842dc8b5b15d60b241838bd523a60514344869709ce0f543578bf70b260cdc1a1956916211abe35a927b267a21ec2cf88352cc62c422dcc52b0a52042c04c87b3060a147c21284e10b711a3611383108b7315ac5c48383028a1d1c273853507aa53fc5b583f10322111c99e88d117450c1604c852b0609147e5e48b7b084a13863038166860f4704313853320be178428f430598fe153204cc10b0a4214a404c830519422f743069789096a2e42182c0990a42042c29486050f660c1431384e10cf205142738307096a5bac434919b0b722d8c1c183f1236519e6357862709c21d8cb75886f0ff21da433c86b7282e1a323b4c6270c5d1d8e31384e12dd621a48cd8afd16fd0c165ca8a0714161fca04cc10b0a4214a43d98099060a1d8c5e38b590d3e46741c08bd30b0e075c0a288691772139c8cd83f124f62fd23b1c4250c1a1d2c34f87bd24ea48b48f2887110d205c48cd961306fa49f43b1876915011ef6306919d096a2e1a3a5c4b516f10c165d78c6717fa1a7c30697a506a221a48ec94cb257a2d1a04cc7b3021614a43de809907da1a7c8ce8683052a051427389110c0a0c141c183f1199a064214ac9610fe62d3a04cc521021614ac44a87b30f7a5e5c21285290e9648b40b8927510d2466c438869f0c0a02648e981452c261a2434b837d199a216414a44ad82a6542214ac4e7032212b42c983370686552c57a4099a4ea21a48cd8871084a181442c927510de1fe4438881f0fc621a491686271a3e5e5c3028b61124a02641c195d30322167c1f38641052a598c3a48af91706552c96582f3146d21661c293450cee493a3a5c6271a3e181442b814509ce53fc25a83d50c4e347c42b86050e960fc41c1819124fa4cf446888a490af2dbc4da89b10fe51f0e3f98b5c8f7b1ecc3bf80670a991ecebc4810a8f3b109430681668eff2df44ec89dd0fe51d8ebbd93448e972df4bcb8b5e8d5f26f44dc87f316e1042e08585df8e4a15321f6cb4d12b225743f943b98a62294a085c52b0a42042c568810b0a422b3c1dc810b0a4214a455788c1151e22f434f927510d2466c2ef83830b725a9cba48a9f107e12b41f6468d93c61fca1f6d6eb10e2207c172868d29f2167ca6d9667200608f41f681831eb5177e3f98a7a89c319b434f862f16e10ee6085852115a5042e290852b0a521d8c3a5810b152e2ae4250842515da2a14313860720be2b1c1c087470d0e12b457484e10d6a469443d8813106a576453785df05ba0d0c1ba86a31eee2b8a085c79d233a042c54a8a73151a189cbcb8a89095a2a4c35a929e82171e748ce869f112a1834937810b15062a9c562838124fa12b4573410b9c8a49bc08583b9095a29d445587f2877339148ce820591721fcc53c410ba4ea21c441987e310d221bc9168e45233a22dc04c87f30321026631387f91c8a1834212869f0942154c35a86af25f24a7c04c8205021605dc00c877f07724bd425c84c12e36055c278479d951649bc53b8ab71536189c06b862f2eb21ad42568ab48e9714a4295874b152e14ac3b1874b15722bb42b58ac705ca0e0c3a38687095a20fc927887b1026270caec474b8ec61484294879d181a1d2a3ceca8b0c1a49bc55b8a9b01ae5d642568ab50706111c93e8ab30d42183c5324769832212b63209195283e0fc499684ad1af11d8e0e7854c8e8f1d1c432475991ba1fca3a5ca8b152a1a7c8ce86272f2e0e0c1648ccd151a2a249b0966915251d1e39e88812e911cb63508a648e43052c9b947178946177237fcdc91d291bee31587c28d33154c318874c8d2b) (ReplayFast.packedGroup 6 0xbb630b81fb06de09d4412928f1cf10ac606286210be60ac4294845c856317cc1b780c327ba05fc73c955106c209d44128229006a097c6dd80c5088244ec9ef81a5033e4e14a628d07079e5754176944b05610bb631d82d285630dbc16986470cb65a5c36b83210ade19fa06dc2ed0306400a061d571018a0dbc13a936301b6492c0c18187078e00da060c0c10186551453840c181861cbcaa2890d0181030e06182b105e20c0e2df857b0d56185c39788e12bf61d6c01484bf0f6d0bc6aa286170e5e0bc44c180c085e3551434f872f24ea21bc1788a3d018307cc060854a85e31fe425083c1232d0ac6aa286171532030c01082b123ca49d42d3887110de11e45f687f915ca4c8c1788a368563030c01091e524ea169c43784790ff21a7c36d8ae5159215441e082b12359030e393869f0db6008430b872f03fe31c4b858be1166a18341a8887110de21a45f687f923b2532c5ca80c3193a581416a830319320f04691932281871a7c5f0860d06a221bc3fc86391aa60bdc5aa83cd063232641e091ad098213ac090861506de0b9442f8f7080431cbc26284f50e4e030c38d8a4913b61b5c34486ad1b661a6cb9e8f7d0e9619a42f8882d07d2345c0108af10d662aec5698ae511ba11ea3a5c4f50e5e1c6c36b89db2e7a15140db8a4306420e0c88b469b8eb21a6cb9e472989ea138a34dc4f50e5e1c6c4ed86891b661b5c52486170e5203fc344816b23a6099434d808b0be2345c3a58a9715162a3c2c3886910225a8c54447598e361c9c30b872f13b613d434491d315311d2e1f297548e531cbc334871b8b921abc2e386572e791ace30685b106a11abe27a866c8d1b260c4ef8a0d121228f233fd12d0d2a3a9c8938f0701c2280a30bc0c50c2e16fc39785292e19185e39786168cfb03c4b2e467b80da1b52031c06303d9013602680e91b1119e627a80088a3f147c2a446758f6a190a336c05710d518064b78f388b1f10944bb857784da3a122b6d4ff1ece13dc273447b90de1fe443887e317da1284306869f07824c8c60a8a372a8e4c7c25c824f081e57e223bc37f0f45117e38f91cc80bb2ac402e978916e510b633d971080bb11ec62b8477163e0b74558805d0b3e10b41c683432cc64924004442d80ba167c23b8b1f08f6315c370845f18b6189c4af8731085a314c2a885a118aa09bcaa096b11782311c21293fd234630ec424862510a110b602e859f08ee48dc58f405d956211dc58f82dd068615b41c6967700ba1c7c2168c588adb15b423b8375163d15b662d8477163e0d0c23d8c57059211dc58f82dd0622085c23d8c570702117c69d8f33109619b43e9856d1eee314a26cc95f26164af42e393ee88f711ec26c842d18b51366aae847b88ee2c7c2ce8c5888ef11dc23d91cd18b111ee22f87da88ef117c23b8c5b08f612d462c447b8e5211dc62d83811562117c62b826f126a502495f888324f6493c62a86b718765c0c62384290c4a300a23bcab108ee0b5c22f8c5904464e9a23bc2d70dc2117c38f88791d82300c5e0809504de108c3dd961918aa18fc38d4315837a0c5223ac26f0cfe19bc3398987126110b64e089c52a8a1fcc62b43ada57e19d21bbc0e301e211d2183c30706e619641bb438bacce016c1c54377aace0c1e1bb8307075a0de440c83ad274214ac5f3430786ee0eb41c182b90d6e493c43f9229085a167c18396b1246e2efc5e191c10b422ecc5e294db0466006a183c3ad07060ae4b5893a10a560c1c5ec442d85720e0c1bb83ad2d621adc927887f103e189cae985d30c06417c4008bda875b0eb41bd865916110eb623d82b886ef1aa45a9852b23610c0e397857b112623841d695fa813302642a342b986060ae4bc48a8c86072a34b4f8b4f069a0ae42168bd310321ebc1818bd117ae1ad41bb8271160d10b635482c9085a2f5c38f8009257a1b4c58383372ad110b616486a9179a1cac216860120cd10b6354862b06fe09bc9b8870b0736211c19b89cd2ba50ae65a78bd505722f3c30484b517ae0c0e1818a8c85732f545a786ab085a0ae41648bd3246e2ea45838bd704e21ad44bd8bd0857310b41bf82b9066e0d0cab48b06885b167c2df8bd329f221241f6d1b50e7620ec04a42b98d5609bc36a83ed17ae12d4302923717a60ae46a08b06857318d43dd92bf2452220c93d82b91a4a2f421f6cba900122f4a181cbcd03e655145e980090bbd0c06392871885c31c7c98d413b8302572202ec2dd257a257c09d805c852b154c35c8791109d09de170868c840b0b3c30a827506de563414f82631d6d06160b88184840309dc26c41cda9d2448a06bc0c1060a14f406b85290a425e24b4384f509d60734100877f0d3e5c2cb75886f0ff25cdc25c820513021f0a102c4eb0d3e5bac43787f92e6e0f041db96eb10e2207c91486052ba6167c08587491749080631386790402181434f919d09421a0cb75829510e221bc4348425103e1fe48cd84b9076e0f04ae988590b3e1d245c1420187da347c42b41cdad0e1b6c1008ca118ce321c5fe8baf06fe183493a84252eba09bc45f8871197e19f45a38827068618c40e64201840208148ce97350ba61d2a102cb870f3a2f4a100cb9106022f720e6c8851989035e060830509fa13d429e80d705ca0dbc894902f01e2400c0d293131eea3f1c112972a81af14a4060830509fa)) (q (ReplayFast.packedGroup 6 0x105487090ed21ae193c5d38752819f1b1433a84db0bfd027e0b8800b21ca07ac02680a31b8a106404f8fb702ca018c061c4ff00da070204fc10906c2013418e94bc80c756ac72084db0b75002e026800b098a43ac2668fb72b56132486b84eb03d6018c74a819b1fca045476490e880c743ac026831d0016131426490d706c207b43c28767099a3edcad58f6109d60ac47f293832e4e2264874400b8016435c20183610171002e02690e9063a07ac031809f1f6e002c7f281ab0185002e1b084eb019e066c74a8f61020e02e4a5b80692e4e002ca7f419b9ec2041c026831d01d2486ca5b844129fe5c9a067c1bd2171027e25f81d080c71de4986880f0f06018c278404da1c20134872840d079a407404f8e9501d2033c7db90eb099a02e204fc1dd079a40740678fb7029a027c98687830335027e0678fb7079a4074420820f013e3d820eec0cf1f6e013434d90e4833743840b4c0f103d9013687083cd203a033c7db814d01e201347b08269019e3edc0268f61079a4074078819b1dfe05a40ee90bf072642c40b790eb029a028c26890d703da10541e34169819e3edc1e6901d01e252fc7f2404da1d6066c77f83cd203a01347f281dd078501360b483cd203a033c7db814d0146013474a8dc924361314224888b219901360678fb703363bfc1e6901d009a03d47658e270832435c86684d129c2120c10740cf83363bfc1e681df019e3d8487485a72039076e26480b8819f0f3480e8361019e0f3480e815303d9033e1e6901d02a604840cd8eff21d607647f287850f0e1d9c97a938303b64394b9390e907a6435ca7f844108aa033a0edc19b1dfe07641e6901d25c6028c0b290e103b601b427f84190c9e0aee0df90e883b70f3480e819b0d0a3bfa0cdc3cd203a066c7f282bb03b63edc0a690eb21d206a422e8e948787068c30c42bb83363f941e6901d119e18620e8c8411ec1066e1e681d103360f3480e82bb02b20c8485842bb812e0f3480e82bb21d5090603684fe83a305c4943419b879a0f0a0aec14d269d02062668bf8809b0f3c25d819b1ec2020402690e502ba09047f281d103b6077480e8fb721d63bfc26680e304d34c1c535419b84823f940d290e8809b09047f28081009a3a540cd81a7066e27d2026c04d010209a426e8fb7079e053c2b743cf84820f3a2b7d0eb04823f9480e856f03ba3bfc22ec08f057509a605193c4848309a4120445980da4f12134c0a3278a01b485c424184d21104040824121ca05741e6901d08b23a5400590e888b30f3490d901c8017110422a81bb21c24334b938f6101e24d240054269809a02041e6901d02b209a474a90e12436112422c42bb8e024382134c081079a407433f90e8809b09a422e8fe521ae020419b824103d61bfc74a804d1dfe4384200951905763eda026c15921c21004026467f83d619fa37fd0e903d6020433fc337037e27d222ed0e908ba435c0d482691d2a43ac7db84d10ade077477f846f29de1d7c3ba8a6b034a3d822b7c1eb0977020419b84ba88bb020419b83cd1d490aee0ef84ba84d30f3480e4081810219fc874409f83423f92040d0b1079a407474a80e904c2419401f8081011202146b3909100a209a487682410dfe439404f840b080a433486b83a904d2098404486c50f81027e12090b104d243b40408089010a359c848805104c2419401f83cd203a3a5407486ff21ca027c15d80a30e864b8c874856f1fca076c0d28fb71f423d8215dd01d029a0c847db409f879a407474a80e904c2419401f8081011202146b3909100a209a487682410146371485f845d1dfe027c7db81d91fca1bfc872871b0576054c7b088cb1e8615bc3a987951bea088238dc40f21c10aee07482bb21211bfe0ad84112a11027e134826120ca0f3480e8e9501d243b40a6809f21ca53043bb81390d371334875409f8112028c04f86188adf52b474a445d856a42421e7c3cf1fc90f3685c81b721d1028e87480a30167117480e40a38ade0c7434d8fe503523a5407481ed0f0a4b8c1e6856f0d363f940f580b31f6e028c9a0941126251a6e2b7831d29163a5433fc1bf217115be0598fb70ade07647f2867f1ec2054c34d81bf29163a5234dc0b31f6e15bc342c1df0c3119fe0598fb70ade077c2d3c1bd0c3115be77f856f21c206ec74a90eb08da043a2b7ceff0ade3f940718f6102a607b43c192f32696438423690ea8adf02cc7db81ab03b61862059c0b321c112fe0d281bb0dfe3f92059c56f21d206ec74a856f097e4074078814d21d207b43c292e30cfe534405990cd088253fc86b90eb11ae169a33fd0e90122169e0d28fe48adf12fc80e80f1029a5cac7b0455983523f9225fc3cf1fca0424874853f21d6439426682a70ee64b8c25f81b51d2912fe72894aa88bb06dc85c4459a9fe43321e7c19f21d10f36a808efe878f39243c1436181e2438218ecdc502b605640a6815321ca42c47db8f6105e30434ad5831d0d0a136c29d42b1835243a2061c9f506421862050c2691ab5011e1b780c304ea4f740bf862105da0bc441282291cf2031402381cb0142021c96040478c420dbc06193dd02fe00b413a80db056215642968dbb05da10840b888250452017456d8acb15aa182402342f186de4f7413a8825045203140d282f085db030c13a836f104a08a4062852905da576c178d4c708b1) (q (ReplayFast.packedGroup 6 0x46011801100de0164b5a89a4804f00240a44011804e01cc0088e5f00aa016c23e8383135d004603980270c8e008c02d802900aa01d4032914b228e10040088f7f030a110402583cb2285004601380232296016c8a380571f96100402a806501ce00448a9418581ce125c3f687ef25e64b8c9a595251fe20684757404b889245440dd8eae804f008c02d8055004e11f463589972a8a26bc010898d117614cc121898e804f55140258027135e01ce011805980aa016c635404b8046009c02a805b2e0210e43d8859f0b7e5e1443c868c804f0df4011805b00b201546a9847d18d645dc8538027133e162443f887b05a22fb439d85bf1336012c2b389ac80973b044ab8c151311009e95a8e81133d00962cf94f8804701cc392805500b611f40c288ad00aa016c23e8185033626b4039966b1232221c02580250046009c01487f30e465dda0c2c073033606144fe80a32f06285c2a98a212ad60da402e896b12661a7c3068ecd2dc621a20c2c073033606142988a210146279c3369545143201b4302836508ea24ca0c2c07303362884aa2805d19da2862039c19b0442061403981d11452467402e41d180e628a40cd8221030a083c0e8805b2f2e27c44db8d53212e1ad44f64073833608840c2820f00b6015c039955700b601544fd926f057214a40d14073833608840c2820f00e614c4214805500ae467470b887b1166204c0f9943303c10616107842900aa015c52e8a210d5e27dc39788d914a207cc0c281e08443066c1108a051442090c46c4221844201744df82431165074602c805703a108860cd820f044228a44fe978b13ce385c43d873b24ea25acab588c88443066c107805b00aa015c1108a0d118607cc0f0817102fe24b4134955713c909a629b91ae8487015402b81f32e0d088602d80550a42068a107c05500b611f40128023004e00a44d789ad132e083c4c782210e5e5dda110c05500b611f44c4805500b611f4110898d0d6e1a7c31386052ebe587c48c4221ab1622b2107c05500b611f44d78057041e555c4c6420fa33a26220eed7452ae1066e395819b0e3e28a20cdc72b00aa016c23e899700b2015c354819b03a319b4bbc86cb19b9066e02e89e711aa1adc28489fc819f066c869407380ce277a037c64700de01cc16480ce835712a4373889283470fe448f419b9dfa11a486e4183abde47c20aec583073619cc36c87c4829307cc2ef41358d5a36fc29d411592d2532a07dc315062103be353908c801b1854373800d087503a621c81810ba103961828546816f094412a8650816703ec0fe40a38166028c3f08ad8814702cc051845f15b9028e05b80b30d52028c53e83810c4e493443f887b0c3e0dec46a805d234e4c145658a9109421d1cb63858f106a2b5453480c3a3e248dc20d86c7282502de05980c315ba1ad456b87af15b21adc55f80b70d520dec46a805d234e2b2c54887470c4a5a5a061c45f0167028c53e80b315b6231c46295450fe62b6205bc0a306fe29f2059c0a314fa2b6c56e8385016622fc53440b395ba2b6c0518a7d096a18241ba834305ba3ddc56a40af86720cecb2a40a381460b841b780b32a8a2b62051c05d11922b7405b8ad9015e0dcc42286a91596469c548856b157e55c405188170e7a207c4408b852d4e2a84312883e816f55c456e836f10322b6c02e818b159605c49168a91233a2afc0c381830dd223240eb8aa10bda18f413c85bc816702bc3c58adc815f191c383873115b6181402e869f11925bac438881f2ba6167c4af8a6906de09d40238a9115b601749d48869102250fc051c17103165764565406580ca3c240db8f2680cb3c240328f031dca02bc05180e51da102be80980ef051a002a051c0571dae041401e814d26fe4cac09a82ef0eee015c76b814b00ca3c0c02d8f1900b23bcc0138acd1e56028c36682431e423bac25b814881470164779805b1e32015c76b814b159a3cac0328f030652488c20180a280cb015c76b80c300ca02bc9948ed0815f03a4725803b0186016c78c802900ea045405780b3080a0ffc7958f1507964e14a8384411dd6158403d80b68167030c02c80571de63b5c0a780b302123b640d18f08822b06c479340e983723c22032c0e91dd601941488f0880cb0bbc01380e91dd6030c02c80571de6091c76b814f00b63c641948e4b0076045476888410eee3c24143800b01d623b403283ff1e560526aaa8f14822b0bbcb7440e985e63b4478481bd1e4d030e02d8f1900ae3b5c2688f28816f016477980571dae01bc03980c31da25ba417782210f2a1d4c05b80cf85a6002a061c2f3265102ce1238d1c81471b34790409f8be25d52026c0511f01002e87480b302ba04540678e9501d2027c7f2804d063a028c87481a51ec2030c7db8105001607b430c94b70316148c292878506fa29f45488adb0ece334449f400b822a43a40618fb70016439404f8fe5034a3d840b780cf1d2a03a4026831d014643ac0f683c7029213dc56c800913ad057604f88cf1fc9045687481eb13ea027c0d58fe4819f43a42ac809fa1720aec04f40c3801643940268dc5019d027e6e2804d0016439404f80631f6e042474a831d09d204d204fc0c31f6e027c08a81710c9e438208ac7530eea0572061cf61013e05c400590e503d601340518dc502ca033c85880c306c205c400590e5083a) (ReplayFast.packedGroup 6 0x6ec13981a52b1e06c4aa0830700e600bc6f4822d0686191c185838f0c010b6e30f80e30d6214ac22f837b2c660bb404581210dc6316c16d8caa85db187c07186b10a56017406180e30c3e0dec358808b037609cc0d2958f08be14acb5886e305da16ec645969d0ad61d1c0518c730a6a01cc35d8c1c85db038c045812106f61b8c16dc3c10d464aec2dd8217093a3b6a139c2732bc102ee4bb87fb146d022e071837b261500be017802b0176022a0e5c0e306f60cfa098c0590381045618f888c81c70dec30f8705022a038c0d49570822b0dec07180db0186191c3718a01264204c49d582750c3e0a8412f802301fe07040bf81cb0a56028a071c37b0976038c08a837b05b614acb88976113661a24b0d81ce85b7038c08a80c30c8e10b42928c9284ff156c08e81c081c704541bd80e309760dec30f82ed0cb22faa071c11501c60dec30f84bb16fa2e7c033870281c70454061837b1fce1cac25d8607084a1b7c02e969d167e288c51386a705ae532cab6904f26ce18ac164826f2bfa11dc3dd83390676522c4d4960f01c61f8c2d6844e822b030c1bd83790d523f9c39591a704fe04541a484e1060e2c2416b815126d20b6c35a834e86930e041bd861f1fce1aa48d3872b018617842e9842508520c1c1a4927b176a0d3e3128be486930e0443f887b245220cc40f91b5126a2c0c3a295d30c4a031c1a48b0d084211f216dc535176904561bd8fe70d52469c39580c30c4e2f643038115165e0b5c164956d209e054423b81670676109c380411586f63f9c39580c30c0e0454597427f86f63f9c3958379171a0dec7f3872b00ba09fc215837b1fce1aa48d3872b0186189c16d81910c4a0d3a215c37b1fce1aa48d3872b0186189c183842520be2e021a7c4a1130a140c39e8b6511020e0cba642db8942154c35a92b524c621f443d890f12262bcc680881305b20b6c282842b0a0509fe1bd861f1fce1aa48d3872b0186189c29a944501462d9431281910d6a111c5cb80fd04fe20cc21095ad079a506a13fc70710fe5a7492640c386f6196430f84e90fc20dec22f86a91fce11348d39789191e2f9c2128cb518ae2e6c1a7827f167613dcbbe85350186308465386250c1632b493d91a50aee21fa27bd6a510ca1ad435b873d195a31dc440974d0c4a308213fc4a10d4e0b5c11c85d718ee1ad46568625184214d413f44e986f6196405144bf84ae1ce2241d20b2d1d11863568642867f0cfc115888c88bb532c5a3444d8a4a10b61bd861f08590de635488d486e3156c0984099804e11345e4402786e20de458293a910ea1f2c434919b004e2f2c32382c907065a9c1cf86b703d60ae402e84f501310de6545802717961174ac88b4c804f2a2c02e8371004e017454584f502910dc61b89545178d0dc62308bcb06e22f1431886b507062f24926887b0e760de42418b04892f0db4ade448388ba2d34307856717850de69138bc886e32f1c5e58461178a1ad440c837106f22c121b8c81904e20dc45a64461978e1184aa28bca88c311845a69789151511863d78460889b187c226805c88c32f2422ec4b50c0a18245e18bc70d5611744bd8bc488bb0e0493d887b08c22f24491845c88c321ec8da859d29962c1222ed523160910861ea94ff122a162a00dc05d0842314422e8c4d092e006c6274421892e1084627445d88ba1184628861711522efc6008375175231242a88497189e120c5b88b1d04de532c31b890288c3125c627845d09062dc40108c3906ea118224bc37b08bb12fc22e87ad189d117602e849718a2108622e8b1d09d218342108bbe89d3120c25a8b70803718ac302848316e20dfc16483ed25721e844248b1d00361944119859f246e580c62495871895136e1de871c897f12fc628805d09b6196462744db81ae150429f92bd08ba2c7225fc4bb092e313a25dc71f1fcd125e2418b71137226f4aa287f31899120e1b7928b155d10861708b710dc24d6c60080c50a524e841ba81a1189e312424b85510c12120c62689a31d061084411826f2455120e29493a105c22dc4627860513720dfc69c92b90905125e34e86a1090731240d08b1c85db14b438242e185c20bb2234c6a10c1a55f222ecaaf2f122dc448e8c39004224446264139829a4c1c09c42a380da0594151443b85ae054220dc5410a7a03921ffc2c9001504d62ad92a68023004409a400d80220032074c01101d1039600880e485db004417640478022011a04cc01101310fe6008851e84030044100420580220812182c0110609035e00880d6867b004419e43a580220e921e7c0110bd10f360088a12879700443a8415f8022057a1e3c0110afd0b3e00882ce825b004409643c3802256ea17fc01105fd0e4e0088fb886e7004481e43698022195a0fac01103e90d9600894cc86c300444a6431d8022168a18bc0111c510c560088e1e8623004470e42e180223832168c0111c150aee0088e00856300446ff428d8022264a13cc0111bf909a60088dfa848700446fc4221802237ca107c0111ba1026e008809a83a300446e741a180220c5a0cdc0111b7901e60088078830b00446da408b8022369203ac0111b1d01ce0088a3a80df00443f4406580221dc202dc0111b150166008882c80af00444314055802235e2025c0111add00de00885d08053004401b40238022022a00ac6270029))))) (q (q (q (ReplayFast.packedGroup 6 0x118cb4a810f1a0e388c6939154821f038489b40b981e2103405c40c19c824af47208463226e37bc06080e1a246119c89440c189ba53a41d885ba812f047c0608097022244bc7ba8157098a44a420684f110124b8c89a81b502463aa2050d2bd1c81025e060912f021e56ac7ba8157007a50a46b68fed226e44a420680e106523c2404b80e708da03343af880b01420c841919117056a4262070c10f01c250a2087d13703a63c2489a810f225105e6a7f9122821f11b40da810f1d51030606081618a7e44d20a3c1b51d5103060608145014504fe36285fe80c705146f780628183058489b8d6d0182051c0e98f09027e3dd4445911b02f23aa4a7a912882f303046b68161028e074c09f81ad1ee904fe1038fed020e3c2404b9687226e3aa40f8813f25fa1f340bc83a50f0253a43b08c6b29dd04fe9e282d0818335b47f69137040e0304070c0f7027d030675480331e120304a77846308de0732060cea91e12038418940a1a1ea091c1288255049a030484c90b9227241bc050911a82ab05547544207836a44d2101c4150d9a0c8c2ff83b12729030687a824d018241ba0edc40303b505d61828548818343d46f7824704a2095484c90b9018244e20aac0ed225105360789128823f06c489a4113a9de3c22088cfed033e44d2050c1030aea0edc6f780ff06c244bc20481132d2a044487a816b0142448c2c68fc7099e4c42089c57504be37bc089937c82230d8419b802b00660edc12f82ff2d2a0a248948ea9041208c42b083c480b7097c02d40c1a70a00cc2c840b184b2016a049c41906c25554131803504160d947ff94d8803b54240ad814d09a9000e0788467000500662588028802f005c00c8617002e011c00b801906ba2cfc65b8093173d00660608017011600640238bae8033011c5d880190182158405889ef002e4ea4438886f10d2207c3fc8811008e00744dd859f03221884062811f16da57d40b88110823f2274b334111973e2a1c033852903e6596408840198182006458040c18ac202c44f780c10c120d443f3886923b234e422e4111894212f427585488183022c66486031692005c0588551196e0b5c04584a126b630dc214862906fe09bc04a83ad09d902c60b9801916fa2c9c049c6a50c120b5c1bf96f08033011c00bc01700322df4bc48aba803303040498019084a022c13a836f07420f0440b80b10fc63a144ad86151991006606080db06de09d40458093084a00642cf856105ca400c0b881872bb2205c0588e85186e18541c58a551991030604981110116005c5d880191296253c06040b18ac21cf443986b28127005c5ae97891531005e00c81110d4a005c2b1811f10d2024c045835117fd024e08f88690fee1f7400c80170aca044410d8563007e0b5c3528561084a1acc0b984a1263e087425c844b01da10440aa874325c652ac05880932ac505560458a5a824703b4a55411f85c6044200bc26f0ac2005c2508099023e21a4091411f802e128404c860b084a27644ee84a7094a044416b86a50aa21b7c8ec874102e60e641a8835910de05d43d58a4d05f2055409487650e660adc2aa401782220b5c35285510dbe047c00b878e823f15844118869023e4c8c091c6b302e5047e377824e802f044416b91d9002e047c1a940178032154436f84250c161d042c2812302e60f049918a1d1742005c415841109961f9422580ed0c9211ac1f04173811631a2091c60b0dbe154421287410c46044440882d70032167c35285610d66141c3f3887110de05cc0ba8bed0f564c8c2b982f905ea277463183bb02aa04a42cc87650466081c399411f869a2baa060c3c10c1610943528351245a21c44378bed0fc61fe499184512a8e087410d8091081e03b4981401980320444060808b003a2ffa00cc0c102221a942a886df084a080c25084d7078228944848c1519be208c41588110ffa576451b809102464a1408f84c909960e9c3c782d705b200645138a5b12ea253a08fc20302220304250890919be1a94212811f081a305441587fd043a1224278961d100d080e06081110116007463440c182221a9406080990c16022c634835110d2476455d94cb2f122df2060c30704062ff4280830b01822ffa185c7e117f90c1e1018bea849f022c5ff42038942044435285510dbe10945128909182a337c08f88231056103440887fd2bb228dc10e80910246080c406878109e2132c6188176840703b410141118ac22c4c593842513de04445128c15023e03b4411882b10221ff4aec8a37043a0244ae7876b04071d54058411196262cfc593811110e229c493a830716910446593860b078210945f687e32646112c98f824f01da103c08880932712080a088cb270782182c3f1931f084a112c07681110ac227bc483890b0aa20bec4bb846b09321a443f792e3043a1fdc40894ab2b81087625083c1146e055c25c41118c162c9c1e08425120e242c2a8886512123a1c5d08817102a1cf42cf824f08221f8c3fc887308964c7c51b80ed02ae1d0c3c9820305f625dc3118b470222159c5a4411182221844330420384060872183c52b141e0bb60f9854a85b707a40f180f701b108b666e84e283972a14aff8aec81c7479453b40c3804213d4072408b8c3e038caa086b10a56117c16d8beb01c61b8c06186470c3e1ac4295845f0b760b6c1bd81cb0116) (ReplayFast.packedGroup 6 0x46621f8028822f564402341138cf20522066c4f50199044637485bb05be0d9c6d78115042a061c039410d869604bc4f0403f807600f401f8e5b0dd606fc7ba403f822200ec089803f1d160434143800282230444089c1b90005044601d803f00823ae47458cf706124f4c2bc855a821f0c84734410d8076002c0868e9f021e0e5c73d410f835e000a086c00b037206b475041078a521e92081c37f150d03ce0c582ba81db106c39840e181c22a6202fc96f00bd038615c8533151d017e8bd8a351f9e45b402f8f8a81bf0fc439780df036e000a06fc72f0a8902c61fd841e813f1854150406989f60b3a02dc4fb0e5e016c1b080b100b201a40e883ab042901ae0c7853f01ae5514275872f0c2e0084070852100d6328c6348bff191212847588e87102a330440184791bae30dc4f98cc680d7008430b872f09d613f427d853f01ae038429080ed00d603cc1678baa80d713ac9aa86b701be006c04c8eb1102a200c26983d51aa631840358c072b5a0c7404f40dfa6aa13ac1678bab0cd2167c2db810301be27ac5dd8c2b1d0e3062081c59f0b6e0fdc06f90290c5a2014217975681e731bc15c8c431d0e31f2076c0e10a7e035c275872f0c2e00845638a9715722b4435b88651d0e2054571880308f2375c97d923481c3038429f80d709fa008429081f51821038629f80d72a8a13f40108c890a42328c29881f5186d037e64d8cb91d0e2fda06ec0d70a95034e35b84a3213621a437985cd0ba6417a066c1f302e9030625783b48173014c02890a0812f1b842d7409385920572017c375005d023e302855c810f13e4043813d10610226a48825c802f330400b8ca280fb184c22b406983ce1a2c1b086d080c71a3c271404d80da1b4a019c4f5098d000e0018033000644d40da81548007018c897807d2246100c0268f7500d2000c7e3810501b901f6031912f009a3dd4034807d226a5a540018fc729fe110422a91291d521034044808f1fda024c3a987f12a4a125478484632a55024e031912f00063f1c0268f7502960fca047c10529c64ba4153408980c644bc89480b9205d01f60018fc7009a4de47ba406980c644bc0018fc7009a3dd4082804f00fa01a4a6a912880d3000c7e3804d1eea04140a5807d02521dbc4078063225e01a4279407d80c644bc0018fc7099e448c262804d01c25a52031c06302c200e60018fc7009a3dd401c80890832105420e9123226a528c89c912900063f1c0268f75029600f43b987770ece01f456687d7213241bc104893f05de171203ec0f101da051c8174039a252000c7e3804d1eea04140a5806314ae131409b877700fa00e4994407d80063f1c0268f75029600f402780590d9a002c89c80f3081e094a01cc2ef00063f1c0268f75029600f402790f50072016c00580f304a2488ca8e840f2236024c89c4063a05e44a40018fc7009a3dd40a592ef02d1013608f902f226a000c7e381a51fda06ec9f38ea8800f178c9e94003812e000c003854d00b900ce0a6902e800f000c00384fb00b9001e0318097205e37bc00383230d9a01943628343213244e406f82031c82014412491231eea101401e84ac800f000c0318097205e43d40ac83972172001c35686ab1c823dd40a6812b296e00e4083907f16863fb2003c165012e40bc89b807d072644a47848ea9011e1c02001c063012e40bc001912f02ca001c8f093c509fe34ac1fe841d224644a4078810e800f000c897816500c6030404b902f0222105400386cd0aae1b0487a911b225205641cb84070f1a42e422483931d51001e001912f012e40bc0a68111082a059489c895f021a39047ba803d02a607b43c187850f0e4bcc9718767006603341d4911b081654240268005000e0ca484c912929a2049c1918ea90072095c76540cda7c2018c06094e9171e0e2c04680d3019a3c22019c097205e3dd40a9895f082a018c6f780330206045c08c9395024e224c09f831900710446001912f2252448c2008110821b0954124810c8223025c817814d02ca13ec08786cd0d8243d40ac839703da42e43c1902907264bcc0898ea8821f025c817895f1c823dd40a981ed0f0e44e44af8e411eea00f45d3804d021b43d419190988007025c817815b09d6018c060913701425a540709123080613241e98807101a1f543ec83e307be0e8c001912881c341f44338d270aae510ca6d40639bde0384087912309be044403196951c82043435682fd0da5018e031805c822703040894111812e40bc070912f098a030408884412252056c0788a14822305e4087d129098a0304070912f0806025c817815b226e13c440387d507c60f7c1d184e5223620343ec800381e2000c24c84950b521104af6913881c3038404b902f1bde05640a990f51eea05141784063812e40bc0318f7502a61534070c4dd224644a426284010182025c81781690f1a1e0c22087d52a4253ec88d83a32bf5018e04b80630a99030607080c1012e44dc894854d08ce137489140e18182118c04b913701c20fe4ae18033225253a4233912281c3025c0608463226e37bc894854d08ce11b48918f0929d2077c1d89117027e24aa060c0c11eea118c04b902f226e03840878fed0382041c89480f108ce11b4a5b91231e1241f407a9695278a34aa087c0a3226e0764784846d22510386060913700ba043c26e80e0821f)) (q (ReplayFast.packedGroup 6 0x142c0df8521036e55ac25784b1040212a434b86bf0dce1b2c09a81810d920cdc075872301ea355c02e805322821d2403b8051011a001400783cb042a085c0588b9b172e2d4c5b29339173902c604580b1196655b459e40b1a59e21c4437881f0f56293458a8b2916762c24243815a80a3014403bc32308a501464b9838d066e07940f1807700a1014eab58181066e020c1fe80b127561f3c1c692b7111e08a472180d9011a0146723805100a6405c86e90cf03b64362029c9d12ad25aba028c08b020201444e896af2d8219343ed4051858a03cc065805300a24272079c0f302ae3de2080c08b125e23c43d48a1a819754240658e7481eb18fcb3c40f385560dfc1ca89d1201d03ae045802900ca142c29084a90dce1b24076861507b61994311863900ba5a7407980f5259e21a48cd80ea81eb022c5ce8b3d12fe31e2079c08b173e210c65b40658d7e1b9c09a8031030258ec03281c329221f3a032c08b0062060428b85f3062200b4b1d956b095e12a436586c903e607c4b3c80650e62149c0798323063e0b6a079c3af016103ae93d87ff2499032e075930280631b9c0188667005202ce17396ab0312083c2878242813b453489f84b71ef500c6018805f8a42028a018c08b095e00a401584b104021afc373813509521a5c3648337041e027418f823d0fbe223c02f810301461cbc0e781cb006216c40b2860527f649f40ea405f8dce12a40b186cb0e4a1c8ca288d5700be46fc3ab405fa732017a04ec6e702c61b2c3648335042a05541c782930e4a1c8c38996030a8610e42198d7d2bae017a018c08b14ee299455c891d155900ae1b7802980520274392802b006205acb5692c101660a62018c02b013a1c9405195790302051a015c09d0e4a1afc015833d0302028a015c09d068a0d1c01486bf0d9200ac2c085230d9612a42578031036a032cabc9679062e18fc05840cb8e4a4b0414c40318a1a027435f86e7026a1c940e08faf0f9e028a015c6c90d7e00a404e872501961b9c09a802b2af206041c6803080571b2c29194ff28421b9c079802b066e058c08040cb8a46067c1d296b90f8215f404192b723e9027604586bf0dce04d401580ed0e6200a404e81c90a2a145c0e886970bd617f410a829b04b648fa04ec08b005603b40798181071e040c88a4029811600ac04e80ed005208341074029811600a40c0802b013a03b435f80f30bf2225c1c78852813b00a40c0802f8e4a028a014c0290d92377428a85172c7649a434b84b1005e17cc9e982090b3235f404e8229011600ac39886e70d960f447b880cb066a59440b140cb81160df4190869504ce310c61e86c3187d0276014963b0a2e377436485f30a2a00bc10485991afa12c49e9869724d21b2c9668321071a1a5439b83d11ee22ab2018c1a303c900a6045802b01da03cc35f86cb0d9202743899679011603b419087130196106c014936509624f4c0e088ff289900a613086e7005206346f4907300624f4c0e0402986424d5c1d286e7066e03d4018851b29ce00a410496031aae040634a8ac514f255b453340f58dce142c2f340cb88361b9c1418439036a52440f080a2813b022c01580ed0dce1afca28871d0bca17d42f983bd00624f4c04e9491051204a204ec29f275604c2015c119005610f4257957e80571b2c08c9589013a197432d83470e5e1c8c37386bf0d9200ac158866706e212c401480cb0bee150c21c85110a16057c02c81c90512149cacc80b08197027401586e70562032c333402b8cba196c373802b087e08042a1409d8232065c364809d0df2145c0da8644813b1b2cac481970d7e1c8c39786c90c3a0d1c0af833d0f9e040404e80f5096603620d1d4910381065e0c081198e5e028a080c4b10a1a5c82065c4b1040103061c7921280270d0c009837525d900be1d984b10231004e103830d044e0d0c16e86ad09b20d0400981b1037600bc36a865f063a1bb40808197066100be00981bb0686081c18689d309b2089c30a888b0d8e191432d802f0dce0a3413e402f8116032c29780a50b75004e1a18207061a274c1a084d90e4608ac30a82dd040a222c8f084ff0d8e389c6a986932b56004c14484830ed2176c21b81c68027354c103822723c208ac30a864705661be4017863d0052036411f80c11316068c8529189002645ca102c343040e0c344e9834109b21c8c16e86ad0daa057c2e38205063a07c4a149652840f0d0c1ba888c84071c9427a87150e4e07ec9df8203036e06d483642038e4a34320fac08b15d9079e1ba8a6c83b34cc42a741d38d420e0c37e41cd89561a2427395590da906e60458af0835b466c8d941a5aaf230120c7d1c50e19055e0a98157206905f637386ad0bf619d49f9406180c2562203ac2eb00e905e68cd96a682cb2a0c562823914d905860338725157505763298159016e19f208dcddd023617e200ac6b70a6e00520adcb17170a2c2a08ed2d50e19033e02782a8806f2b443438af0803f007c0674031806200ac08e8036803f28fc00f415584521cdc34593da829b0dd4001414b8db6108c938927482371a5c173811b04d101169478044828f071428981c6827f0d0c1138375078d04f63198354826f1c94bd2412f82fa57da095c3750c42031413983c282530abc3bd41278bea0ef49bb829c82070e0c08141238c8e039208fc5fb08c1) (q (ReplayFast.packedGroup 6 0x7f40db93c506fa0cdc0118e2708320504635831f071a320c2cd8bbd073a2eda041c08302da1b341f392ff09fd020e0c686cb0d8a00e4036808308b20b42041c083063611f42408cd880df17749d54069803e06e202dc0210e5e185c001806f00d202140fc81fb063a037c3349545051e016c07040858e5e0372037c1b701ad01a63978069010a01fc0fc806e80d3087c05a806901bd02d6397911100160e5c82881f903f60c7405a421f8e5e185c06f821f0d8a05bc27d83032a7a19a41c98c82851f1cbc8c542818c1e011a13ec60d11ce169210fc6cd01bd007e0518725003d0676a658162822307d456781d715dd041e323829b23090096051802505f22aac1c18107004a0be4555827d154e03940ce402584fa041c5538605114e29d40888aab06020df469c92b907da2a8c5318849004a48da0ceca9d0d6e087c54d4111822209f2083ca9b00422a7430b8a8904fa1a7c93a849f10de1fe406f84eb2eba12e41478aa281cb03943128107156a4b3c434919b07060c2c0ce819081cb0394193828103ae2a92140c0e5014613d401081d705022a9c2da88392cc60cdc7918a62820f1ad41f58107061a29da083c0a32cb649ec43d873b259e1d7498a810701310c9e07281d70d6a0c3454d4281864e0c2c14043278222039419381d715450c9e07290710ace1f9c05184c511562a6c23d82e115110a06312828114fe2acc41f830d861a4b3a140c6250ace21a48cd82810c4a159c434919b05ca0c9c0cec83f014649ec927802115cd039607280a32b0611fca7f8c1b0bf6390427a84a90dce0ca40e885210b8237740b8833d1ee20674061433d94ee569c5594329814658ac072c0a300361a7c0108383159e5bac43a87cb09ea24ec0f580e4864f0df498442bb853607661b7800282230c2c53a401faa8a080c38a85e5227a21e414682bb04fa08340fa867903b205d40888251047e007c06585a12e8e20bc4108571182a0edc28e8130803f44f443c86cf0d56170c9dd86d300b2007a088d54503ea19e40ba887904fa080c146913d041a0f74298811101961b3c35585c327761b4c02c90d282232684ba340278e1e24e4928802681f75a1c0029679071a0b74abd83bd01f65912039c2750dd216ec088822700e5066698581992b1d047e3738341023d0c4e0f980c2861b05e443440d38a66034a185c635060a18bc434955e840713d41018174860b09bc1c286350e150116022906c83b30764998830486130e24aee430782ea07ec9df42f98e4a24f213cc6790e4a080c1fc410194e60c4c183810106260be41868b5c8203040417c8b5d06260c245ac830b0d6e1ad415c81912b1248cc17b806d07de08f400182790d7a0c52080c2ff02010c2e08082f916ba0c2c384887b0e76161a186c2b90a6e0c345a5431385f22d741848b5916a20c4c29982b900422d4a189cb510132040417c8b5d07060f62185c2f90c6a2d72184c09905f22d740808309057246745a8830b14e60c3609d8b528617040417c8b5d06120ae434f8b4b0f4e385a184c1010d3e0be45ae860506122d2c312844303210c26080869f05f22d74b75886910225a8c5a88a73060f562c5a942ff8d3e026217cc2f92a8a2d6217cc2f90e4a2d4a17cc64716a619e40ba82c9001603fc9df422f85f22cd400d837505f22cd40cb92cf10e20d0c5f692bb13a6085c17c8b35032e1a7c17f822f044e326430492cb0ae62f841db80c5009634fa17fc2f9166a006c173814c85f3173c17c42fd8d5616fc36a42f9972a532c0cb86a12ae50bd6009829a85e317640e842eb8c8e0a6c00141f7991e1fd463b403383ee00ca00cc375251247da008c6e700320042015c02d0055022e16286528057089c1b94005868600ac0024037811600da076c08b01d9005e04580168397022c0e542e781165e62171c08b18fd0b7e04596c085b3022c47742c5811657aa15dc08b2bbd0ade0459354856b022c41e42b3811623da157c08b10510aae04588948553022c41b42a781163042150c08b13550a7e0458900853b022c482429b81161cc214cc08b19510a4e0458cc0851b022c563428381162daa13ec08b155109a60458b1a84cf022c659426381163242130c08b143d097e0458a1a84bb022c5c4425b81162bfa12bc08b128d094e045894284a3022c568424d81162e4a124c08b18dd090e0458b44847f022c55c423181162cf2115c08b195d08a60458cb6843b022c5ce421b811631e2107c08b150908360458ae88417022c5f442098116308a102c08b191108060458bb083e3022c66341db811632120eac08b1979073e0458c328393022c61b41bb811633220d1c08b1759065e0458ca28313022c64f416b8116330a0b2c08b1691058e0458a6e82bf022c596415b81162cca0abc08b0a5d05560458bba826b022c5fd413181162a5a094c08b17bd04660458b108203022c5ad40f581162fda079c08b12f103ae0458c968197022c57140b181162fc2046c08b18f901de0458c5c80cb022c632405381163182028c08b188500c60458b248053022c5bd400f8116301a002c03103021b9c0028667001e146421e843f0561003e01486c9006200143738667001e06dc30a818126ca1b9cb5585f30df217bc193400f8116586c0c097410e6100160458031096212bc1008065000a12ccabc80ec800b022c014803100ca) (ReplayFast.packedGroup 6 0x1163238044802302d4008405b80b60042135c2fd002101f603e801084cf0c0c008401380260042122c6470ed905d6323817481db191c07642439a7e004211dc3f10021037e06f8010813f027c008406b80d6004210fc3ab0021072e32381ca8423191c173400d801a0042101c61700210086010801083ff191400841fd8c8e0b7a0fdc211002107de167801083eb09ac00841e78fa200420edc49b0021075642a8010839f08ec00841bb8516004203dc07b002106e62f88010834b0fa400841a3863a00420cdcd5300210656b848010831b5a04008418baa8a00420c4c6472641060e43b801082fb15ec008417985ee00420b6c1ff002105ae72c8010828316cc008413f8b7e004209bc647053504d62db8010825b1cbc008412b8c760042093c6390021044630a8010821b184c00840ff8b92004207cc66100210336334801081270ee402e408f8a5204aa039c7252f5d019e1b5807280ab0084066404786fe024a01ac72505c5009e1b6810c8023009c0338055002207cc27a80d70a8d009e013803518ce310400880d3008d009e0338027006a0692013c067004e015401a800306ea0dbc5918b79011e0334620408f802200d448e968718cd009e013978900aa1c9402385010221009e02a8035156e00d45bc8137008e009c1c0974c804f011c00886330a6a00d443d8381235e248c0b880272b522c8a02ac03500b9011e01a804700aa2adc01a958b00b9011e0238055806a006a023c047006a319c02a8ab680cf00d455b4047806a3104383804701da2adc01a8011032a0c445bc891d030204fc5914047806a31040088003008e0654033404780060dbc01a8c410e0e00445bc891d008e2c8a033cb79123a091202ad5792d0e0e34b3c92b7000a17cc0c0812d0a2e0cb42fa93d100aa03fc90381b5090501569e881b7037e049c0f24047871e05f201ac055006a004434f8067008e0d44434919b011e148409d96bb2c12065457e8011181e0ae413e8b86811f004434f835110d2023cbc480f914660c145b440f9af120c145c8408f80221a7c1a888692336023cbc48afd060a2e1a047c01106a221a4bc48625070649f41828190808f01540338035008e4d6c008860d0b9a1754967978910d22d641c0870a808f0044306805500ce011c294852101f1011e008860d00aa019c01a80472d765824b0d81950572023c0c18b5912fe2c3a023c0110c12183402a8067006a07cc07c8383008e325417081a117222cc448e80c318d9011e00886090b9a175496781d710d230a438581a1008d03e60088bdd03ae2ee2033c011006a07cc06b803500ce0bb205fc7252d0d00d605f8725006a080c5624035817e00d456782f915060c041be872500221a7c43c80252e3a19ac109881b152a2b8495f81a10ad229b201ac2f915060c041be872500221a7c29081d110f25adc01a8025227a2b1457383fb093e1ae41ee885d223e0b5c0f340bf80222bbc07292cf158a019643486b702f1015602a8b9b00221a7c03280bf01460044ab5957917ce09f461040bf80ca01545cd8011017e028cabc838d03ee05141bf88bf27e62cea05fcc8f00ca028c008957918424b74378406580aa2e6c008830b1969015618482ba808f011c5b4401184ce004418981f48023004402a816b0311015602a80bf03b614cc0324055817e0154032c0f9037501560b681890282068c05f801102e2076c1c0835b05aa0b5c121837506864aec4e9966504ee085c02a806503aa2e841339359026905b6008816b830207d20a0c1f502fe004205fc01102e2076c0e78141037614dc05f85cb031102fe05f818b0021050618480bf839e00440b881db034607d40a081890a6210a4a18881510361cf495f888102d606ec05f94cb048502fe1c681db0abe21b405f416b8d6e18cc1c0871082830604008c0110376099c180838d03e902fe9e8816a802300440ed8267017e14cc0c4813b03e902fe13380112b9200440ed86b703125cc443d8813017e04d45208064817f4d6c13340118e0e073c0088383017e068c31981db0a6e1adc388887b236a532c12182f50299004605f81a30c66076c29b86b707061c4443d91b52996090c008959303ea0dd40e88193031204d47b98064817f25040fa4011846607d40ed866302d608f40088941034500460ed85370d6e198c0b586330e2221ec8da887f29960b0412180c702821b9c3cb84af002202fc09a92b32dfe07520a0c1db0d6e1c5c0c440f9aaf207d2022c04501f241b207fc0ff2af207949e894910ed216e207fc301014503860b2803102b627fc08c40b38b420a62052c21d070208a2015c035005502169e894511061020eb7a81c2809b1d8c199804d0ce901be34b80b28073346c4cc4023868a008c27d83688047008c75986cb0071008e3658023007301b401c4023810a0294041806f0d961b3401191e1278a398c01c81b705a645447a48ade814b1b2c52b841901c200e2037c6cb0d9a19a407f819b014a179403740e1836606dc64140dd86fe0e0c10040a58d9a1b2c33480ff03361bd40428083014a262c0ab918a814b1b3436585f10302000c0db8516810b46fc36286cd00460d0c52b905708324f1406286210282029422d81b7086a10c4af982b106323e1c3cc833481071b2c38c80238d9600e403691e10d9600e403681b30d9a020c0c6816d03d6)))) (q (q (ReplayFast.packedGroup 6 0x3d499d8a430b25019e1ba802100ce0404137838501220b2438393710736000c1cf8005066e03b40f5814504ee13d40978a4480cf0db40428066812318b431980f50c4a0552044c09913aa1f4c4514085830e09eca1f408383ee07fa03fc13709b64e9202bc4330c42015a024d1bf009a00140c581fd0c0a0c2415287db01f64032016c04903a200b42908083010a00140c081e1292203640e381c300fe0dd41784083800a0214290818101065b341ba835681070014b0d852103a202140c085170bfa1a5c0ef832b042a089c0a382910105021609d8004810302cc11540638292001201dc5291d6900ce01d805b000a07a407b8033036e06d40f78003010a018c2738a4301024d5c36a8157012204dc044819503ea09942094089821a02242ca817881231c749e894510bca0222042c05b000a07a407b83cd004600ec0db81b1010900ce2a08032810b13147b68fbd265212fc4b6408189ce105c0d18085026d00ee8a7800500b607cc01d404983e6001201dc0af00b600140f4803b01ee01247f781ef0346024405a856d227e02040608eac81033f242628080812302bc02d800503d200ec0248fef1f9213140608ead017a15b489f8081a292024404094d1229a1d4c011877521f6053c6c340c18366445205ec005021a02f416d40b583ea076c0c681e703f60a241f28d270f81012609b91508077001438e966b28a2524409593b90ada3f2475691490092013c01d82a50fe6082a057c05b015e03047e440af815e016c10d8fc91fde445408481b3035e3ab47bd809110824ca43b9818b0efa18143ed8176815f016c7e480af016a030626684d1229a451420a8a56816b31ec10d830b1ce65012057cfef0a020e94b1d80af099a13448a694e9228902be88a81b3035e3ab47bd80910e41028e0e6822c814303cc3418964813b09d4adc800480cb1bdc43787f90469017e0c0815680b7078c002404daaf2001201bc21116f900be3139561073e0e6c0ae8f32804f2d944c889950fe50096080895312aa1fca00fc141246d001602d8005004a0c2455d821100060dbc0124005800a00dc00f80270c0a5bac438881f2ba5009e00280a1070600bc01386b714cd00be00f86050d424ea49fd887110ea1adc40f87cb117222d4b388f231276103c05740278c4e007c3028005070655f434f8a64804b028c00f8005009a297c35080250cf213d45438a790d6e009a012c01f000a013452f93a910ea1f2c0128a87070624ec0f58122804b1c9405a83fe800b01340028025005e2a1c2af834301461c9433c9536805f013400280a114f21adc3838025003e29dc34f802782064fea012c04d000a062c543801f004a039453c402580ca007c02692cf14ed0016051801f06da000c0b0802500b600bc374802708c2001400d8abd0d3e1adc9fd837d27e5001600f836d0006016c0518161004a001402f8567259e183c559405f8dd2009c2308627003e18144388869103e466c1df81991f8640ac09c80f12ce1016e00f805b014500be24b800581460014012814c800b007c002805f014614a4017836d0006150406b402f809a007c53d80e30201001601781b7033e06c4001809d000a0f3a04ec09d005e06dc001854102ad027629480a2805f0dd4001802f00be007c06b89d6809b028c026801f06160582026c04d00060dd404e889f113605ac3f9801e813b013438c837d117e007a026c04d01390286072801e813b000c1ba8a7105ae007c111922680df17ec00940698e7e4ea2026c30b003d00de00f869f0e59009600f80e502c1007e01b834d003e0e3c01b811f02c60304012804d066e0014034806f2ad203fc161828d03760ba2034c04d066e00dc1a6811f0395013608f816300d200dc1c080c1009a032c07f828d00da028408d86ab0139028687f86d320f20bcca9480a11efd0276065823f018201a407f828d00da0094254811f02c600dc1c0801f023604dc07695291a2e3aac72095d7013903fe08f816300d2059c01b40cb823e058c060803700d201bc0ce86d7047e01b44bf828c80df00dc08f816300d204d410686b504e1013608f816301820094373806f04960cb43b1804d06661a5c9c9811b054603fc14b406f8182047c0b180250dce1aac065811b04d60a8c037832e81971aac03480370702030401286e7110a013406586d0823f0dd4060c037069a009400f813102c60d0c08f80c0826300dc03481ab070204c20d5c025000a000a098c13105de00dc012806903ba0cbc196823f1c8208e44b6828d03560c620eec0030d16046c0cec12d0145046e00f8037004a01a4076811b051a059e4bf823e826300dc1a6801f071d032e11b820c806f083cb5f80258516009401080a2804b00dc098828b04a2032c10782e5047e400c0b895d90e7a220440b881f0c0e01a41c195d3170a51a42cf802525fe20fa065c069006e04c43038251084a059a01bc0690c4e007c12886dd051e0a6c0ce8025006e5d3443f887b102646d40ee820f04de532cb0781630342032a0eec251047e12840ee419d853618841458069033a083c3748275240208342238281019506760ce862504190676034844724f6032c43d91b50342067214dc06906fa0e04aee820e851f028c128842926b60092145c25100d20a348e0802505161094098935b01450a2e14682512e6a01a205ac647060d) (q (ReplayFast.packedGroup 6 0x25c3dd88472996574c118859f0082020200dc001017e0b243388027046100660009579017e0822007c26905420a0c1c082d7005d0026004800100320174018800f00520144016801b0a62044c0b99789005500a601b9789005100de31482d7006e05cc16480670ce100de02e82d7005a006c29a81508033000400480312af205cc02e803700a2006435d817f200613d403a4037800255e40b9805d005a006c31383bf10f6204c15b853326b63ac4012402b887600a200cc02905ae4da435a862500a500260008009001e1aec1ba803700360604b1d80e90136089cac982770056006412283230f7d00de000959100520024007957902e60e0402e935b004a1094303957902e6564401486e10076469401b805310fe1894b6e8050807756441378028806f00943038627234a583c02980770c8247c449392368013118c0009591006e006c01691bf0bf607f400480350552041a01bc0012b2200a4214802702e60e04ba6887f06860b74ac880292cca01dc2a886032689009e1ba80bf071a0d0c95d807f0e31000601e8027008608bc00089dd008a5e243f98b7c8003010c013803d045e00dcb758869102221c440f8001042257d40b8803f0c0a12840f9817509d60fd4090803b170a0092022c68313b100fe175836f0c0a11d45cf403d806e000402196eb10ea1f2c434919b10e2207c914860507061bf4ba684b50c52181416494f92ce20afc49d839b091a123c236825502b254cca84826d2b7224a201bc03f000200dc34f8629008a0dd402e8003007a1a74ad481a102e201cc09e88a4808b1814350869f08ea2bda01fc0010c52045c01ec0250592122403840378d3e010c00d40018086009c000822f006e0e0cb7588750f9621c440f86270c0a55f437e86b70a722074164967112761e0c1cd815902d100de34f801a8003000401e803703e6048a01bc1f301ae05fc1b780db2b2257340e24001807a00fc00081f301ae00dc2a54001859218ac302826f07da0dfc02387a10f8a212405b82bf057a0e7c329865101ce056420781ed2a121e0c0008734806f009c01b403f807a00fc9ad81f30c0a12d40618b61233a2d7a01fc3830c4e181401286f310e221d43f19229103e1f2c46682c9098601c41cd839f081e124c05b8159057e542201ec03d004e0bac302837506de2bec5b28b9f2d3a1a840e9927d288a18940c8403d804e04dc01f86050de621c4914810a804f0c24abc8027007a044c58a806916c900f60138309008600f4022886923b202fc59794cb171901169d48113165d00f6013803d2dd6044c10c403d90e2011401280c50079011640f8b84807b044c4348811007a59e41c6814500ba17ccafa817100b607a481281b7008900f61848605007a11d45c0403d8c0a024a013c37500061c94abc8309009200f40128489004d00f60d086050de621c440f837500061c94184803d29f2167c02081912b0e2e5a020c375018a188413981a10d5a1b9431f85972c06341c471845b1ffe481c02593cf062e09fa01ec1a10c0a1bcc43491d910de1fe443892290216025401e80410fce1a0433984c113910126302808a808718140168049008600b4027c37505d5010e01680430612018a021d1bf005a02441758099009e06dc021404f804a122401681812c765aec15280ab201a24746054043805a024409b91bf004a026401f82eb0302140430281bf037a1bcc02e887110ea1f2c0278043001618ac9e781892d3a0b1c12084ee809f3cd472d891b1e8a50e403240438596009424884930c0a1b6c0218e7b072e0e540a98e9f1d5e5424027810e8087192c16180250926112422293b7134e3fcc6ae940b25d6209c30d8042813300b404882eb026e06042808099059a460c0df81bd1e3d02663158070812300b430280498092022e5ab86f2811310a41eb4085af120372031c13703b100d6315804d04520014031803500a9018e0268025045200b40cb806302e20804137860706fe22440b94063809a08a4002802d032e08142518201004a0dfc16480630aa2154c3378677052607c40428165090a1e842da9245026608cca58859a810b00d466592b280c70b24137802d032e10940f986e10c0e468c17d874d0f421eec3fd87e5057a532c063816505ba05cc0f281e106420dd4b3280d105250136002800980120134012957903fa0e34abc871d0c4608249e884230c0e087410d822b0dc209bc2a983dd0d3258548d187eb108e20bc2399297055a490202cc21b0a620014abc8208801301340048062809b09e410e804d03fa001404282c906fe0e340a290bb279e0164b4d4085800a08741c6839105920dfc85d8259061d019e06a8476804b0094105802500ce093c05f8004804b00140428067004a2fac044802500ce25f44c087f2811300140f980d7025a152a012c18b000a0c24abc80250c520224016804901321a7c164835e81130c2408082ff2dd621c491480990142042a033c00500ce0e1c731806782020c2c033820a810b5e24080406780ce0ae401681290a66027408086b70c6a222443f887d10f648a440f8803236a532c08c82dd06ea0d0c95d8f77042e02c42a8808505921d1416280892c4611942d593b30115021635684a3010a04b40ea87de810b0b741a1812d066223cc95e406780ce04640108005028a5e24080956d04e20cdc35a84f52aae) (ReplayFast.packedGroup 5 0x389c0dc8019048600940ab8d19000e06f42808287122e228400e83230172006c48d8153015a3a2c2249082803b245c45082250036246c49094a3020a1ddc0678e8b0e9e3f7a00dcff31f124edc75c4007800205b401181c1000e027a001c1bf0005005e00086cd019a06e400c816d0d8a003c0b7802300fa009464183931ec60d0c142400f803200040b786cd019a06e41328015002e06a4035824323c2017c0128e270072003a00cc00102de106427f820304ce54f200bc0010d9a06e403e80251906069c00140158002062a007d1691d8e11248c2400b89f6037a000c0010009002611889350439000600c8001001e08a4004959106ea00d401881928013002400c800f000208a401682c90422002c0b280170d4e5e24100803505ae4d6c00181c9050e00b41558055111e2524102859f052a07c2007d789002a189c1648019000200ac00d8231053a0a7c12d815f005a0e0435b815b249e14cc43f887d11060384245881f10061f2c9ad800f085200a41cf839b06ee00741238860803700ac16480190012000400d8027026e002c9e7818909fe4af2013c381005a00ec12480370d6e493c43f8bed06ea181c799859f246e009c9918217257500ee0f9838106ea189c01d935b004a15ac01e924d056a4c2c4578121011a09bc05d403d8c0e0dd443f887d10f61f8c40f87f9102634ecaec859f02e248dc068808c807700b41538747006f0094ad4803182f6023a00dc627043a0974016849f049a006c299856b10f6009440995a926b605c4a1a828280570c4c00080150032013c1184015803200240009789002a00b410e80a505d608e4030821a802b5e2431382c90012000400a824d04c625fc16b81f3049205140184015af120004015802f006e0a9c21d800100565e240178037054e189c164825704a60974141801b085221fc43e92290916207c4018029002a123c1c186b7031e047419c801c802b189c00a936b0caa11c42ea81910b3e0f542cd83832b6100de015978905920064000803705060214ba688830f960e6c0a2833709ea028c394403785ae05140f98627006311dc06381e109ea4cec37d402f843a0abc21d402b80121284bc486a700320004015821d014a25fc16b85d704361ad4312822a80570024bc4800126b6009430384250ad60c4c12e826f2811009e14c802d01d5006e12683bf04b9006600083090032044c10e4019803218a40008309009a55ac05f825f04c2098c164801b004e068407e823105ae532cab484770f760cdc19d83390192122c1c8950904360164014c48d0111009e0008309009a55ac05f826f0032098c214862905660a642a886032c1e))) (q (ReplayFast.packedGroup 4 0x17200bc6b50c62493443d873b259e0172007c0150c62154c007836304425db41be802504da0174306869f029649f4612400f802a060436d96bd1ce6045c16a837d004a183402e821906a249f44378c7b01de2cfa004c00d00125afc10e4009801a005402e826f069a08a41c1800100de002411887bb12fe09c410d86b50456066c0bc814307de08f4104818523560054114802529fe05f4b7f8298801b0054007834d2d3a00340008005002e006400a8229045609bc1a6969d24f621ec8da800906860b7496f87df040d006600a82630002001409a822903060abc0bc8233034a073c18b82090c6a0d34ba6802f10fe08c491486ad0686491433d82c30f3d005e00a830b1926017400a801902f2005c612826f0426216c6558171028a00cc45f8325063e599459f4019802a005c6128cb1010e084c655817d00f604fc0a2856d0792388c3ef883100da049422a8082802f060c0a28015117e2cfc1a182dd27e60cc41ba87df0229003e00a800d000202745cf969d171a087402e92cf03ae2d94434818303590036000800d001e02745c08b8d01a60872007c001001a0c2c10d82d90d6e029c0098230801b0054114809d173e004c59f969d117d001e0c0800c80071b2c00b8003004605bc000800f0d9a087c066801700d6478481b83fd04ca) (q (ReplayFast.packedGroup 3 0x1400080de800f001427e8001000a07e411d4005801a5afc00a8001001a00240078005002e049c0c0969d00362e7c00980191956009434e800704fa309200dc635024e0604088830b00320094306801b08d255f457d869d003e2e5a00dc12703021adc5c081352b120c5435e80f88033148c02b4017802a32c4bc4830b0321004e00a8001024e007c03c8b3f01520092007c0150012003400784a9000a5a24b27802500ba004c1be92f72d39004eb5f80150c1a154c34f927524fa21a45cf96e31849003e007800d0002001c002400f800a005400486db001a0004007969d0026005c5cf8c7b167e0b5ca6587b901de) (ReplayFast.packedGroup 0 0x2001401080050002001c0058009000601ac0fb80108013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34868 : (runProg 6 (evenMask 217) (s34868,get4 s34868 0) p34868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h46 h48 h64 h78 h86 h87 h91 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34868 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,Z7399,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4641,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),(R Z5709 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,(R Z6614 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z169 68),Z3885,(R (R Z7553 u46 46) u104 104),(R u68 Z169 68)⟩,⟨(R u86 Z1107 86),(R Z4974 u15 15),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5809,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z2928 57),Z6797,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z384 u104 104),Z4305,(R Z7706 u104 104),(R Z384 u104 104)⟩,⟨Z1320,Z5339,Z1320,Z1320⟩,⟨Z2295,(R Z6078 u104 104),Z2295,Z2295⟩,⟨Z3207,(R Z6986 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z629 78),Z4511,(R (R Z7838 u46 46) u104 104),(R u78 Z629 78)⟩,⟨(R u32 Z1557 32),(R Z5552 u48 48),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2610,Z6354,Z2610,Z2610⟩,⟨Z3446,(R Z7146 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7438 u104 104),(R u65 Z23 65)⟩,⟨Z888,(R Z4668 u48 48),Z888,Z888⟩,⟨Z1871,(R Z5734 u48 48),Z1871,Z1871⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6670 u64 64) u104 104),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4066 u15 15),(R Z7617 u64 64),(R u65 Z208 65)⟩,⟨(R u86 Z1127 86),(R (R Z5005 u15 15) u48 48),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u57 Z2089 57),Z5834,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),(R Z6840 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z440,Z4385,(R (R Z7751 u30 30) u111 111),Z440⟩,⟨(R u91 Z1373 91),(R Z5376 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u78 Z2378 78),(R Z6154 u46 46),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3293,(R Z7030 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u78 Z683 78),Z4537,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5572,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2667,Z6418,Z2667,Z2667⟩,⟨Z3538,Z7191,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3808,(R Z7468 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,Z4701,Z970,Z970⟩,⟨Z1924,(R Z5757 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2844 117),Z6717,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4091 u15 15),Z7660,(R u86 (R u78 Z268 78) 86)⟩,⟨(R u23 Z1155 23),(R Z5023 u15 15),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2161 u46 46),Z5862,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3092 124),Z6876,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z532,Z4408,Z7774,Z532⟩,⟨(R u91 Z1423 91),Z5407,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2496,Z6226,Z2496,Z2496⟩,⟨Z3341,(R Z7078 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4561 u48 48) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1729,(R (R Z5665 u48 48) u106 106),Z1729,Z1729⟩,⟨Z2704,(R Z6478 u46 46),Z2704,Z2704⟩,⟨Z3613,(R Z7252 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3856,(R Z7506 u104 104),(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R Z4940 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1976 u104 104),(R Z5781 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2906 u104 104),Z6752,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u4 Z335 4),Z4258,(R (R Z7677 u64 64) u104 104),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R Z5043 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z5990 u30 30),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6940 u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4479,(R (R Z7805 u104 104) u111 111),(R u68 Z577 68)⟩,⟨Z1495,Z5533,Z1495,Z1495⟩,⟨Z2560,(R Z6292 u64 64),Z2560,Z2560⟩,⟨Z3386,(R Z7117 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R Z753 u111 111),Z4590,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1788,Z5686,Z1788,Z1788⟩,⟨(R u53 Z2735 53),(R (R Z6546 u30 30) u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3674,(R Z7337 u104 104),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3726,(R Z7410 u64 64),(R u1 Z10 1)⟩,⟨(R u65 Z840 65),Z4646,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),(R Z5716 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),(R Z6628 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3934 u106 106),Z7567,(R u68 Z173 68)⟩,⟨(R u86 Z1114 86),(R Z4991 u15 15),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2033,Z5816,Z2033,Z2033⟩,⟨(R u121 Z2933 121),Z6804,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4310,(R (R Z7719 u46 46) u104 104),(R u1 Z398 1)⟩,⟨Z1328,(R Z5356 u48 48),Z1328,Z1328⟩,⟨Z2321,Z6110,Z2321,Z2321⟩,⟨(R Z3232 u64 64),(R (R Z7000 u30 30) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4516 u106 106),(R (R Z7849 u46 46) u111 111),(R u78 Z634 78)⟩,⟨(R u91 Z1592 91),Z5557,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2623,Z6374,Z2623,Z2623⟩,⟨Z3472,(R Z7151 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R (R Z7447 u30 30) u104 104),(R u65 Z27 65)⟩,⟨(R u86 Z897 86),(R Z4672 u48 48),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u53 Z1885 53),Z5739,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),Z6682,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4078 u15 15),Z7635,(R u65 Z218 65)⟩,⟨(R u23 Z1132 23),(R Z5010 u15 15),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R u121 Z2121 121),(R Z5841 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z6847 u30 30) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4389,(R (R (R Z7758 u30 30) u64 64) u104 104),(R Z462 u14 14)⟩,⟨(R u91 Z1381 91),(R Z5383 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u78 Z2389 78),(R Z6166 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u124 Z3301 124),(R (R Z7035 u64 64) u111 111),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4546,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1689 65),Z5579,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2673,Z6430,Z2673,Z2673⟩,⟨Z3563,Z7200,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R (R Z7476 u104 104) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),Z4708,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,(R Z5762 u106 106),Z1937,Z1937⟩,⟨Z2865,(R Z6728 u111 111),Z2865,Z2865⟩⟩,⟨⟨(R u23 Z291 23),(R (R Z4096 u15 15) u48 48),(R Z7664 u111 111),(R u23 Z291 23)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z5028 u15 15),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2194,Z5871,Z2194,Z2194⟩,⟨(R u124 Z3096 124),(R Z6883 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z546,Z4416,(R (R Z7783 u46 46) u104 104),Z546⟩,⟨(R u124 Z1435 124),Z5417,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2503 u111 111),Z6238,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3355,Z7086,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z703 78),(R Z4565 u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1750,(R Z5670 u106 106),Z1750,Z1750⟩,⟨(R u124 Z2710 124),Z6502,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3617,(R Z7261 u46 46),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3873,(R Z7518 u46 46),(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R (R Z4945 u15 15) u48 48),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,(R Z5788 u106 106),Z1984,Z1984⟩,⟨(R Z2910 u104 104),(R Z6763 u64 64),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4274 u106 106),(R (R Z7684 u46 46) u64 64),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5049 u15 15),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6002,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6953 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4486 u48 48),(R (R Z7816 u64 64) u111 111),(R u68 Z587 68)⟩,⟨Z1499,Z5538,Z1499,Z1499⟩,⟨Z2580,Z6306,Z2580,Z2580⟩,⟨Z3415,Z7126,Z3415,Z3415⟩⟩,⟨⟨(R Z757 u111 111),Z4600,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1799,(R Z5691 u48 48),Z1799,Z1799⟩,⟨(R u117 Z2739 117),(R (R Z6558 u30 30) u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3684,(R Z7352 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z7423,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z4651 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1838 4),Z5723,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2781 117),(R Z6642 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3958,(R Z7577 u64 64),(R u1 Z180 1)⟩,⟨(R u86 Z1119 86),(R (R Z4995 u15 15) u48 48),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2042,(R Z5821 u48 48),Z2042,Z2042⟩,⟨(R u121 Z2941 121),Z6824,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4374,(R (R Z7729 u46 46) u64 64),(R u65 Z421 65)⟩,⟨Z1336,Z5361,Z1336,Z1336⟩,⟨Z2339,(R Z6130 u30 30),Z2339,Z2339⟩,⟨Z3237,(R Z7013 u111 111),Z3237,Z3237⟩⟩,⟨⟨Z639,(R Z4525 u48 48),Z639,Z639⟩,⟨(R u32 Z1611 32),Z5562,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2646,Z6382,Z2646,Z2646⟩,⟨Z3483,(R (R Z7169 u46 46) u64 64),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,Z7453,(R u65 Z31 65)⟩,⟨Z914,Z4677,Z914,Z914⟩,⟨(R u117 Z1903 117),Z5746,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z6694 u46 46),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z4082 u15 15) u106 106),(R Z7642 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨(R u23 Z1140 23),(R (R (R Z5014 u15 15) u48 48) u106 106),(R u23 Z1140 23),(R u23 Z1140 23)⟩,⟨(R u121 Z2128 121),(R Z5846 u48 48),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2979 121),Z6856,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4394 u48 48),(R (R (R Z7763 u30 30) u46 46) u111 111),(R Z490 u106 106)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5393,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2412,Z6182,Z2412,Z2412⟩,⟨(R Z3314 u96 96),Z7048,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4553 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1700 65),Z5586,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2692 u60 60),(R Z6446 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3585,Z7229,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3832,(R (R Z7485 u46 46) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),Z4716,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1949 u46 46),(R Z5767 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2881 u64 64),Z6736,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z316,(R Z4103 u15 15),(R Z7669 u46 46),Z316⟩,⟨(R u86 Z1224 86),(R Z5034 u15 15),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2207,Z5962,Z2207,Z2207⟩,⟨(R u124 (R Z3100 u123 123) 124),(R Z6900 u64 64),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4420,(R (R Z7793 u46 46) u64 64),(R u4 Z555 4)⟩,⟨(R Z1468 u30 30),Z5524,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6262,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,Z7093,Z3373,Z3373⟩⟩,⟨⟨Z734,(R Z4573 u106 106),Z734,Z734⟩,⟨(R Z1763 u106 106),Z5675,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2723 53),Z6514,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3637,(R (R Z7282 u64 64) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,Z7531,(R u68 Z161 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R Z4951 u15 15),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1998,Z5795,Z1998,Z1998⟩,⟨(R u57 Z2917 57),Z6782,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4285 u48 48),(R (R Z7691 u30 30) u104 104),(R u4 Z352 4)⟩,⟨Z1296,(R Z5056 u15 15),Z1296,Z1296⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6018 u111 111),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6965 u104 104),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z599,Z4493,(R (R Z7822 u64 64) u104 104),Z599⟩,⟨(R u86 Z1535 86),(R Z5543 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2584,Z6322,Z2584,Z2584⟩,⟨Z3422,(R (R Z7133 u30 30) u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z786 78),Z4608,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1808,Z5696,Z1808,Z1808⟩,⟨(R u117 Z2743 117),Z6570,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3691,(R Z7369 u64 64),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7430 u46 46),(R u1 Z18 1)⟩,⟨Z873,(R Z4660 u48 48),Z873,Z873⟩,⟨(R u68 Z1859 68),Z5730,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2785 117),(R Z6654 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3971,(R (R Z7596 u30 30) u64 64),(R u1 Z192 1)⟩,⟨(R u86 Z1123 86),(R Z5001 u15 15),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2055 u48 48),Z5827,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6832,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z428 65),Z4380,(R (R Z7744 u30 30) u46 46),(R u65 Z428 65)⟩,⟨Z1340,Z5368,Z1340,Z1340⟩,⟨Z2346,Z6142,Z2346,Z2346⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z7021 u64 64),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R u78 Z679 78),Z4529,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5567 u48 48),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R Z2661 u123 123),(R Z6400 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3495,Z7186,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R Z7460 u64 64),Z35⟩,⟨(R Z941 u27 27),Z4688,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1911 117),(R Z5753 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2833 117),(R (R Z6706 u64 64) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u86 Z257 86),(R Z4087 u15 15),(R (R Z7651 u30 30) u64 64),(R u86 Z257 86)⟩,⟨(R u23 Z1151 23),(R (R Z5019 u15 15) u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2157 u46 46),Z5855,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3013 57),(R Z6862 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4402,(R (R Z7768 u30 30) u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨(R u32 Z1405 32),(R Z5398 u48 48),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6210 u104 104),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3323,Z7071,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z695 78),(R Z4557 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1717,Z5659,Z1717,Z1717⟩,⟨Z2698,Z6462,Z2698,Z2698⟩,⟨Z3593,(R Z7242 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3839,Z7493,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),Z4730,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1972 u104 104),(R (R Z5772 u48 48) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2892,Z6746,Z2892,Z2892⟩⟩,⟨⟨(R Z330 u87 87),(R Z4116 u15 15),(R Z7673 u104 104),(R Z330 u87 87)⟩,⟨(R u57 Z1244 57),(R (R Z5038 u15 15) u48 48),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,Z5975,Z2217,Z2217⟩,⟨Z3105,(R Z6931 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z563 4),(R Z4473 u106 106),(R Z7800 u111 111),(R u4 Z563 4)⟩,⟨(R Z1472 u30 30),Z5528,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6278 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3380,Z7109,Z3380,Z3380⟩⟩,⟨⟨Z742,(R Z4585 u106 106),Z742,Z742⟩,⟨Z1771,(R Z5680 u48 48),Z1771,Z1771⟩,⟨(R u53 Z2728 53),(R Z6534 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3647,Z7295,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,(R Z7538 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R Z4970 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2022,(R Z5800 u48 48),Z2022,Z2022⟩,⟨(R u57 Z2921 57),Z6791,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4291,(R Z7699 u104 104),(R u68 Z366 68)⟩,⟨(R Z1313 u30 30),Z5331,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2278 124),Z6042,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3197,(R Z6976 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4505,(R Z7832 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u78 Z1545 78),(R Z5547 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2606,Z6342,Z2606,Z2606⟩,⟨Z3430,(R Z7139 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z797 78),Z4618,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1816,Z5701,Z1816,Z1816⟩,⟨(R u117 Z2748 117),(R Z6598 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3710,(R Z7393 u46 46),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,Z7402,(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4642,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1827 4),(R (R Z5710 u48 48) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),(R Z6618 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3886,(R (R Z7556 u64 64) u104 104),(R u68 Z170 68)⟩,⟨(R u86 Z1108 86),(R Z4975 u15 15),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5810,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2929 57),Z6798,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z387,Z4306,Z7710,Z387⟩,⟨Z1322,Z5352,Z1322,Z1322⟩,⟨(R Z2316 u46 46),(R Z6086 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3208,(R Z6991 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z631 78),Z4512,(R (R (R Z7839 u46 46) u64 64) u104 104),(R u78 Z631 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5553,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2611,Z6358,Z2611,Z2611⟩,⟨Z3469,Z7147,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3775,(R Z7440 u46 46),(R u65 Z24 65)⟩,⟨(R Z889 u22 22),(R Z4669 u48 48),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u53 Z1874 53),(R Z5736 u48 48),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2806,(R (R Z6672 u64 64) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z212 65),(R Z4068 u15 15),(R Z7621 u104 104),(R u65 Z212 65)⟩,⟨(R u86 Z1128 86),(R Z5006 u15 15),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u57 Z2095 57),Z5837,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),(R (R Z6842 u30 30) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z450,Z4386,(R (R Z7753 u30 30) u64 64),Z450⟩,⟨(R u91 Z1375 91),(R Z5378 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u78 Z2383 78),(R Z6158 u111 111),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u124 Z3295 124),(R (R Z7031 u46 46) u111 111),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4538,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1659,Z5575,Z1659,Z1659⟩,⟨Z2669,Z6422,Z2669,Z2669⟩,⟨Z3539,(R Z7196 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3809,Z7472,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),Z4702,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1925,(R Z5759 u106 106),Z1925,Z1925⟩,⟨(R u117 Z2846 117),Z6723,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4092 u15 15),(R Z7661 u104 104),(R u78 Z269 78)⟩,⟨Z1182,(R Z5024 u15 15),Z1182,Z1182⟩,⟨(R Z2162 u46 46),Z5864,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3093 124),(R Z6879 u46 46),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u91 Z535 91),Z4413,(R Z7775 u64 64),(R u91 Z535 91)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5410,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2499,(R Z6230 u64 64),Z2499,Z2499⟩,⟨Z3351,Z7080,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4562 u48 48) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1734,(R Z5666 u106 106),Z1734,Z1734⟩,⟨(R u124 Z2706 124),(R Z6490 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3614,(R (R Z7253 u30 30) u46 46),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3861,Z7510,(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),(R Z4941 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,(R Z5782 u106 106),Z1977,Z1977⟩,⟨Z2907,Z6756,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z339 4),Z4270,(R Z7678 u46 46),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R Z5045 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2238 u111 111) u123 123),Z5994,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6942 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4480,(R Z7806 u104 104),(R u68 Z580 68)⟩,⟨Z1496,Z5534,Z1496,Z1496⟩,⟨Z2573,Z6294,Z2573,Z2573⟩,⟨Z3390,Z7119,Z3390,Z3390⟩⟩,⟨⟨(R Z754 u111 111),Z4591,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1790,(R Z5687 u48 48),Z1790,Z1790⟩,⟨(R u53 Z2736 53),(R Z6550 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3675,(R Z7339 u46 46),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3727,Z7412,(R u1 Z11 1)⟩,⟨(R u65 Z843 65),Z4647,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),(R Z5718 u48 48),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),(R Z6630 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3938,(R Z7568 u30 30),(R u68 Z174 68)⟩,⟨(R u86 Z1115 86),(R (R Z4992 u15 15) u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2034,(R Z5817 u48 48),Z2034,Z2034⟩,⟨(R u121 Z2934 121),(R Z6805 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4311,(R (R Z7720 u104 104) u111 111),(R u1 Z404 1)⟩,⟨Z1330,Z5357,Z1330,Z1330⟩,⟨Z2326,Z6118,Z2326,Z2326⟩,⟨(R Z3233 u64 64),(R Z7003 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4517,(R (R (R Z7850 u46 46) u64 64) u111 111),(R u78 Z635 78)⟩,⟨Z1595,Z5558,Z1595,Z1595⟩,⟨Z2634,(R Z6377 u104 104),Z2634,Z2634⟩,⟨Z3473,(R (R Z7159 u46 46) u104 104),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,(R (R Z7449 u30 30) u46 46),(R u65 Z28 65)⟩,⟨(R u86 Z901 86),Z4673,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u53 Z1888 53),Z5741,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z6686 u64 64),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4079 u15 15),(R Z7637 u104 104),(R u65 Z219 65)⟩,⟨(R u23 Z1134 23),(R Z5011 u15 15),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R u121 Z2123 121),(R Z5842 u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6848,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z466 u14 14),Z4390,(R (R Z7759 u30 30) u46 46),(R Z466 u14 14)⟩,⟨(R u91 Z1384 91),Z5384,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u78 Z2390 78),(R Z6168 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u124 Z3302 124),(R Z7036 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4547,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1692 65),Z5580,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R Z6434 u46 46),Z2678,Z2678⟩,⟨Z3566,(R Z7201 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3828,(R Z7477 u104 104),Z88⟩,⟨(R u4 Z982 4),Z4713,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1945 u46 46),(R Z5763 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2869,(R Z6730 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u23 Z297 23),(R Z4098 u15 15),Z7665,(R u23 Z297 23)⟩,⟨(R u32 Z1200 32),(R (R Z5029 u15 15) u48 48),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2195,(R Z5950 u64 64),Z2195,Z2195⟩,⟨(R u124 Z3097 124),Z6887,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4417,(R (R Z7786 u64 64) u104 104),(R u4 Z548 4)⟩,⟨(R u124 Z1436 124),Z5521,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2504 u104 104) u111 111),Z6246,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3357,Z7087,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z704 78),(R Z4566 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1760 u106 106),(R Z5671 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2715,Z6506,Z2715,Z2715⟩,⟨Z3619,(R Z7264 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3874,Z7520,(R u4 Z158 4)⟩,⟨Z1018,(R Z4947 u15 15),Z1018,Z1018⟩,⟨Z1985,(R Z5789 u48 48),Z1985,Z1985⟩,⟨(R Z2911 u104 104),Z6779,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4275 u106 106),(R (R Z7686 u64 64) u111 111),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R Z5050 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z6006 u104 104),Z2242,Z2242⟩,⟨Z3158,(R Z6958 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z589 68),(R Z4488 u48 48),(R Z7817 u64 64),(R u68 Z589 68)⟩,⟨(R u86 Z1531 86),Z5540,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2581,(R Z6310 u30 30),Z2581,Z2581⟩,⟨Z3417,(R Z7127 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z758,Z4601,Z758,Z758⟩,⟨Z1802,(R Z5692 u48 48),Z1802,Z1802⟩,⟨(R u117 Z2740 117),(R Z6562 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3686,(R (R Z7358 u30 30) u46 46),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,Z7426,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4652 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1848 68),(R Z5725 u48 48),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2782 117),Z6646,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3966,Z7586,(R u1 Z181 1)⟩,⟨(R u86 Z1120 86),(R Z4997 u15 15),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2046,(R Z5822 u48 48),Z2046,Z2046⟩,⟨(R u121 Z2942 121),(R Z6825 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4375,(R (R Z7735 u30 30) u104 104),(R u65 Z422 65)⟩,⟨Z1337,Z5362,Z1337,Z1337⟩,⟨(R Z2342 u111 111),Z6134,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3246,Z7014,Z3246,Z3246⟩⟩,⟨⟨Z640,(R Z4526 u48 48),Z640,Z640⟩,⟨(R u32 Z1612 32),Z5564,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2649,(R Z6386 u46 46),Z2649,Z2649⟩,⟨Z3489,(R (R Z7171 u64 64) u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R Z7455 u104 104),(R u65 Z32 65)⟩,⟨Z917,Z4678,Z917,Z917⟩,⟨(R u117 Z1905 117),Z5748,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2820 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4084 u15 15) u106 106),(R Z7643 u30 30),(R Z250 u14 14)⟩,⟨(R u23 Z1143 23),(R (R Z5015 u15 15) u106 106),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨(R Z2131 u106 106),(R Z5848 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2981 121),(R Z6857 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z493,(R Z4396 u48 48),(R (R Z7764 u30 30) u46 46),Z493⟩,⟨(R (R u91 Z1392 91) u123 123),Z5395,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2413,(R Z6194 u30 30),Z2413,Z2413⟩,⟨Z3317,(R Z7052 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z692 78),(R Z4554 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1703 65),(R Z5653 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2693,(R Z6448 u64 64),Z2693,Z2693⟩,⟨Z3587,(R Z7232 u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,(R (R Z7487 u64 64) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),Z4718,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1955,(R (R Z5768 u48 48) u106 106),Z1955,Z1955⟩,⟨(R Z2883 u64 64),Z6740,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z322,(R Z4106 u15 15),(R Z7670 u111 111),Z322⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5035 u15 15),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2210,Z5966,Z2210,Z2210⟩,⟨(R u124 (R Z3101 u123 123) 124),Z6904,(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4469,(R (R Z7795 u64 64) u111 111),(R u4 Z557 4)⟩,⟨(R Z1469 u30 30),(R Z5525 u48 48),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6266,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R Z7094 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z736,(R Z4574 u106 106),Z736,Z736⟩,⟨(R Z1764 u106 106),Z5676,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2724 53),(R Z6518 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3641,(R (R Z7289 u46 46) u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,(R Z7533 u104 104),(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4967 u15 15),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2000,(R Z5796 u48 48),Z2000,Z2000⟩,⟨(R u57 Z2918 57),Z6785,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4286 u48 48),(R (R Z7694 u30 30) u111 111),(R u4 Z353 4)⟩,⟨Z1302,Z5328,Z1302,Z1302⟩,⟨(R (R Z2268 u48 48) u60 60),Z6022,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6970 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z618,Z4494,(R (R Z7827 u46 46) u111 111),Z618⟩,⟨(R u78 Z1536 78),(R (R Z5544 u48 48) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2585,(R Z6326 u104 104),Z2585,Z2585⟩,⟨Z3424,(R Z7135 u30 30),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z788 78),Z4613,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1813,Z5697,Z1813,Z1813⟩,⟨(R u117 Z2744 117),(R Z6577 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3692,(R Z7376 u64 64),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,Z7432,(R u65 Z20 65)⟩,⟨Z879,(R Z4665 u48 48),Z879,Z879⟩,⟨(R u68 Z1860 68),Z5731,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6658 u46 46) u104 104),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4057 u15 15),(R Z7611 u64 64),(R u1 Z193 1)⟩,⟨(R u86 Z1124 86),(R (R Z5002 u15 15) u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2056 u48 48),Z5830,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2946,(R Z6833 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z430 65),(R Z4381 u106 106),(R (R Z7747 u30 30) u64 64),(R u65 Z430 65)⟩,⟨(R u91 Z1368 91),Z5371,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2347 u111 111),(R Z6145 u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3261 u111 111),(R (R Z7023 u46 46) u104 104),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z680 78),Z4532,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5568 u48 48),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2663 u123 123),Z6402,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3498,(R Z7187 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R Z7462 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z952 91),Z4690,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1913 117),(R (R Z5754 u48 48) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2834 117),(R (R Z6708 u64 64) u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4088 u15 15),(R Z7654 u104 104),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u23 Z1152 23),(R (R Z5020 u15 15) u106 106),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z2158 u46 46),Z5856,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z3024 u27 27) u60 60),(R (R Z6870 u46 46) u104 104),(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨(R u91 Z525 91),Z4404,(R Z7770 u104 104),(R u91 Z525 91)⟩,⟨(R u32 Z1406 32),(R Z5399 u48 48),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6214,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3331,Z7074,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z696 78),(R Z4558 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1718,Z5661,Z1718,Z1718⟩,⟨Z2699,(R Z6469 u104 104),Z2699,Z2699⟩,⟨Z3594,(R Z7244 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3840,(R Z7495 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),Z4731,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1973 u104 104),(R (R Z5773 u48 48) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2894,(R Z6747 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R Z332 u87 87),(R Z4118 u15 15),(R (R Z7674 u46 46) u104 104),(R Z332 u87 87)⟩,⟨(R u57 Z1245 57),(R (R Z5040 u15 15) u48 48),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2219,Z5978,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6932,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4474 u106 106),Z7801,(R u4 Z564 4)⟩,⟨Z1473,Z5530,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6286,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3382,Z7110,Z3382,Z3382⟩⟩,⟨⟨Z743,(R Z4586 u106 106),Z743,Z743⟩,⟨Z1777,Z5681,Z1777,Z1777⟩,⟨(R u53 Z2729 53),(R Z6538 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3651,(R Z7301 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3882,Z7539,(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R Z4971 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5801 u48 48),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2922 57),(R Z6792 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4293,(R Z7701 u46 46),(R u68 Z371 68)⟩,⟨(R Z1314 u30 30),(R Z5333 u48 48),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u124 Z2285 124),(R Z6062 u30 30),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3200,(R Z6978 u46 46),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z626 78),Z4506,(R (R Z7833 u46 46) u104 104),(R u78 Z626 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5549 u106 106),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2607,(R Z6346 u64 64),Z2607,Z2607⟩,⟨Z3441,(R Z7141 u46 46),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z799 78),Z4620,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1817,Z5703,Z1817,Z1817⟩,⟨(R u117 Z2749 117),Z6602,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3712,(R (R Z7394 u46 46) u64 64),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,Z7403,(R u1 Z8 1)⟩,⟨(R u1 Z828 1),Z4644,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u4 Z1828 4),(R Z5713 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2755 53),Z6622,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3926,Z7559,(R u68 Z171 68)⟩,⟨(R u86 Z1110 86),(R Z4977 u15 15),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2029 u111 111),Z5812,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2931 121),Z6799,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4307,(R Z7711 u64 64),(R u1 Z389 1)⟩,⟨Z1325,(R Z5353 u106 106),Z1325,Z1325⟩,⟨(R Z2318 u46 46),(R Z6098 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3209,(R Z6992 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z632 78),(R Z4513 u106 106),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u78 Z632 78)⟩,⟨(R u23 Z1568 23),Z5554,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2618,(R Z6362 u30 30),Z2618,Z2618⟩,⟨Z3470,(R Z7148 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,Z7442,(R u65 Z25 65)⟩,⟨(R Z890 u22 22),(R Z4670 u48 48),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u53 Z1879 53),(R Z5737 u48 48),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),(R Z6674 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4074 u15 15),(R (R Z7627 u46 46) u111 111),(R u65 Z213 65)⟩,⟨(R u23 Z1130 23),(R Z5007 u15 15),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R u57 Z2100 57),(R Z5838 u48 48),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2955 57),(R (R Z6844 u30 30) u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z456,Z4387,(R (R (R Z7755 u30 30) u46 46) u104 104),Z456⟩,⟨(R u91 Z1378 91),(R Z5380 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u78 Z2384 78),Z6162,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3296 124),(R Z7032 u46 46),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4540,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u1 Z1663 1),Z5576,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,(R Z6425 u104 104),Z2670,Z2670⟩,⟨Z3540,Z7197,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R Z7473 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),Z4705,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1928,(R Z5760 u106 106),Z1928,Z1928⟩,⟨(R Z2857 u87 87),Z6724,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z4093 u15 15) u48 48),Z7662,(R u86 (R u78 Z274 78) 86)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z5025 u15 15),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z2189,Z5865,Z2189,Z2189⟩,⟨(R u124 Z3094 124),(R (R Z6880 u46 46) u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u91 Z538 91),Z4414,(R Z7778 u46 46),(R u91 Z538 91)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5413,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R (R Z2501 u104 104) u111 111),(R Z6232 u64 64),(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨Z3352,(R Z7081 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4563 u48 48) u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1738,(R Z5667 u106 106),Z1738,Z1738⟩,⟨(R u124 Z2707 124),(R Z6492 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3615,(R (R Z7254 u30 30) u111 111),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3866,(R Z7511 u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),(R (R Z4942 u15 15) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1981,(R Z5784 u106 106),Z1981,Z1981⟩,⟨(R Z2908 u104 104),(R Z6758 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z340 4),Z4272,(R Z7681 u64 64),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5046 u15 15),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2239 u123 123),Z5998,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6945 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4481,Z7810,(R u68 Z581 68)⟩,⟨Z1497,(R Z5535 u48 48),Z1497,Z1497⟩,⟨Z2576,Z6298,Z2576,Z2576⟩,⟨Z3412,(R Z7122 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z755 u111 111),Z4592,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1796,(R Z5688 u48 48),Z1796,Z1796⟩,⟨(R u117 Z2737 117),(R (R Z6554 u30 30) u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3677,(R Z7342 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z7416,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4648,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1836 4),Z5719,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2761 53),Z6634,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z175,Z3942,Z7573,Z175⟩,⟨(R u86 Z1116 86),(R Z4993 u15 15),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2036,(R Z5818 u48 48),Z2036,Z2036⟩,⟨(R u121 Z2939 121),Z6821,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4312,(R (R Z7722 u64 64) u104 104),(R u65 Z415 65)⟩,⟨Z1331,Z5358,Z1331,Z1331⟩,⟨Z2328,Z6121,Z2328,Z2328⟩,⟨(R Z3234 u64 64),Z7009,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z637,Z4520,(R (R Z7851 u46 46) u64 64),Z637⟩,⟨(R u91 Z1598 91),(R Z5559 u48 48),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2635,(R Z6378 u104 104),Z2635,Z2635⟩,⟨Z3475,(R (R Z7162 u64 64) u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R (R Z7450 u30 30) u111 111),(R u65 Z29 65)⟩,⟨(R u86 Z903 86),Z4674,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u53 Z1891 53),Z5742,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2817 53),(R Z6688 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,(R Z4080 u15 15),(R Z7639 u46 46),Z225⟩,⟨(R u23 Z1135 23),(R (R Z5012 u15 15) u106 106),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R u121 Z2125 121),(R Z5843 u48 48),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6852 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z472 78),Z4392,(R (R Z7760 u30 30) u111 111),(R u78 Z472 78)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5388,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u78 Z2394 78),Z6174,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3304,Z7038,Z3304,Z3304⟩⟩,⟨⟨(R u78 Z689 78),Z4548,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1694 65),Z5582,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2690 u60 60),(R Z6438 u111 111),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3569,Z7220,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,(R (R Z7478 u64 64) u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),Z4714,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1947,(R Z5764 u106 106),Z1947,Z1947⟩,⟨Z2878,Z6733,Z2878,Z2878⟩⟩,⟨⟨(R Z303 u15 15),(R Z4101 u15 15),(R Z7666 u64 64),(R Z303 u15 15)⟩,⟨(R u32 Z1202 32),(R Z5031 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2196,Z5954,Z2196,Z2196⟩,⟨(R u124 Z3098 124),Z6893,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4418,(R Z7787 u46 46),(R u4 Z551 4)⟩,⟨Z1447,(R Z5522 u106 106),Z1447,Z1447⟩,⟨(R (R Z2505 u104 104) u111 111),(R Z6254 u30 30),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3359,Z7088,Z3359,Z3359⟩⟩,⟨⟨Z732,(R Z4569 u106 106),Z732,Z732⟩,⟨Z1761,(R Z5673 u48 48),Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R Z6509 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3620,(R Z7274 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3875,(R Z7522 u30 30),(R u68 Z159 68)⟩,⟨Z1023,(R Z4948 u15 15),Z1023,Z1023⟩,⟨Z1986,Z5792,Z1986,Z1986⟩,⟨(R u57 Z2914 57),Z6780,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4277,(R Z7687 u64 64),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R Z5052 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2246,Z6010,Z2246,Z2246⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6961 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4489,(R (R Z7819 u46 46) u104 104),(R u68 Z590 68)⟩,⟨(R u78 Z1532 78),Z5541,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2582,Z6318,Z2582,Z2582⟩,⟨Z3418,(R Z7128 u30 30),Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4604,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1803,Z5693,Z1803,Z1803⟩,⟨(R u117 Z2741 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3689,(R (R Z7361 u30 30) u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z7427,(R u1 Z16 1)⟩,⟨Z859,(R Z4653 u48 48),Z859,Z859⟩,⟨(R u68 Z1853 68),Z5726,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6650 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3967,(R Z7588 u30 30),(R u1 Z182 1)⟩,⟨(R u86 Z1121 86),(R Z4998 u15 15),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2052 u48 48),Z5824,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2943 121),(R Z6828 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4376,(R (R Z7737 u30 30) u46 46),(R u65 Z424 65)⟩,⟨Z1338,(R Z5366 u48 48),Z1338,Z1338⟩,⟨(R Z2344 u111 111),Z6138,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R Z3258 u111 111) u123 123),(R Z7015 u64 64),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨Z641,(R Z4527 u48 48),Z641,Z641⟩,⟨(R u32 Z1614 32),Z5565,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2658,Z6394,Z2658,Z2658⟩,⟨Z3491,(R Z7172 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3793,Z7456,(R u65 Z33 65)⟩,⟨(R u23 Z924 23),Z4685,(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u117 Z1907 117),Z5749,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R (R Z6700 u46 46) u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z4085 u15 15),(R (R Z7646 u30 30) u104 104),(R (R Z253 u14 14) u22 22)⟩,⟨(R u23 Z1146 23),(R (R Z5016 u15 15) u106 106),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2145,(R Z5849 u48 48),Z2145,Z2145⟩,⟨(R u57 Z3010 57),(R Z6859 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4397,(R (R (R Z7765 u30 30) u46 46) u64 64),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5396,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2415,Z6202,Z2415,Z2415⟩,⟨Z3318,(R Z7067 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z693 78),(R Z4555 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1706,(R Z5656 u48 48),Z1706,Z1706⟩,⟨(R u124 Z2694 124),Z6450,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3589,(R Z7234 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,(R Z7488 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),Z4720,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1968,(R (R Z5769 u48 48) u106 106),Z1968,Z1968⟩,⟨(R Z2884 u64 64),(R Z6742 u104 104),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4113 u15 15),Z7671,(R Z328 u87 87)⟩,⟨Z1235,(R (R Z5036 u15 15) u48 48),Z1235,Z1235⟩,⟨Z2212,Z5970,Z2212,Z2212⟩,⟨(R u124 (R Z3102 u123 123) 124),Z6910,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4471,(R Z7796 u64 64),(R u4 Z560 4)⟩,⟨(R Z1470 u30 30),Z5526,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6270 u104 104),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,Z7095,Z3376,Z3376⟩⟩,⟨⟨Z737,(R Z4581 u106 106),Z737,Z737⟩,⟨Z1765,Z5678,Z1765,Z1765⟩,⟨(R u53 Z2725 53),(R Z6530 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3642,(R (R Z7291 u64 64) u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,Z7534,(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4968 u15 15),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2001,(R Z5797 u48 48),Z2001,Z2001⟩,⟨(R u57 Z2919 57),(R Z6787 u104 104),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4288 u48 48),(R (R Z7696 u30 30) u64 64),(R u68 Z361 68)⟩,⟨(R Z1310 u30 30),Z5329,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2274 124),(R Z6026 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6972 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z619,Z4497,(R (R Z7829 u46 46) u64 64),Z619⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5545 u106 106),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2601,Z6330,Z2601,Z2601⟩,⟨Z3425,(R (R Z7136 u30 30) u64 64),Z3425,Z3425⟩⟩,⟨⟨Z791,Z4614,Z791,Z791⟩,⟨Z1814,Z5698,Z1814,Z1814⟩,⟨(R u117 Z2745 117),(R Z6578 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3696,(R (R Z7384 u46 46) u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R Z7433 u64 64),(R u65 Z21 65)⟩,⟨(R Z885 u22 22),(R Z4666 u48 48),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1864 68),(R Z5732 u48 48),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2787 117),(R (R Z6662 u104 104) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4058 u15 15),(R Z7612 u104 104),(R u65 Z202 65)⟩,⟨(R u86 Z1125 86),(R Z5003 u15 15),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2083,Z5831,Z2083,Z2083⟩,⟨(R u57 Z2951 57),Z6837,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4382 u106 106),(R Z7749 u30 30),(R u65 Z431 65)⟩,⟨(R u91 Z1370 91),(R Z5374 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2376,(R Z6146 u104 104),Z2376,Z2376⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7025 u104 104),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R u78 Z681 78),Z4533,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5570 u48 48),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R Z2665 u123 123),Z6406,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3505,Z7189,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,Z7466,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z958 91),Z4692,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1914 117),(R Z5755 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2835 117),(R Z6710 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4089 u15 15),(R Z7656 u46 46),(R u78 Z263 78)⟩,⟨(R u23 Z1153 23),(R Z5021 u15 15),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2159 u46 46),Z5858,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3090 124),(R Z6872 u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z526,Z4405,Z7771,Z526⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5401 u48 48),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2492,(R Z6218 u46 46),Z2492,Z2492⟩,⟨Z3337,(R Z7076 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z697 78),(R Z4559 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1720,Z5662,Z1720,Z1720⟩,⟨(R u124 Z2700 124),(R Z6470 u104 104),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3595,(R Z7248 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3841,Z7501,(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),Z4732,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1974 u104 104),(R Z5777 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2900,Z6749,Z2900,Z2900⟩⟩,⟨⟨(R Z333 u87 87),(R Z4119 u15 15),(R (R Z7675 u104 104) u111 111),(R Z333 u87 87)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5041 u15 15) u48 48),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2224,Z5982,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6934,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4475 u106 106),(R Z7803 u104 104),(R u4 Z566 4)⟩,⟨Z1474,Z5531,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6289 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,(R Z7112 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z745,(R Z4587 u106 106),Z745,Z745⟩,⟨Z1782,Z5683,Z1782,Z1782⟩,⟨(R u53 Z2732 53),(R Z6539 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3671,(R Z7306 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3883,Z7544,(R u68 Z167 68)⟩,⟨(R u86 Z1103 86),(R (R Z4972 u15 15) u48 48),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5805,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z2926 57),Z6793,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4297,Z7703,(R u68 Z372 68)⟩,⟨Z1317,Z5335,Z1317,Z1317⟩,⟨(R u124 Z2287 124),Z6070,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3205,(R Z6979 u111 111),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z627 78),Z4509,(R Z7835 u104 104),(R u78 Z627 78)⟩,⟨Z1553,(R Z5550 u106 106),Z1553,Z1553⟩,⟨Z2608,(R Z6348 u64 64),Z2608,Z2608⟩,⟨Z3443,Z7143,Z3443,Z3443⟩⟩,⟨⟨(R Z809 u96 96),(R Z4624 u48 48),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1818,Z5704,Z1818,Z1818⟩,⟨(R u117 Z2751 117),(R Z6606 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3713,(R (R Z7396 u64 64) u111 111),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R Z7405 u104 104),(R u1 Z9 1)⟩,⟨Z833,Z4645,Z833,Z833⟩,⟨(R u4 Z1831 4),(R Z5715 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2756 53),(R Z6626 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3930,(R Z7562 u46 46),(R u68 Z172 68)⟩,⟨(R u86 Z1113 86),(R Z4978 u15 15),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2031,Z5813,Z2031,Z2031⟩,⟨(R u121 Z2932 121),(R Z6800 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4309,(R Z7712 u104 104),(R u1 Z392 1)⟩,⟨Z1326,Z5354,Z1326,Z1326⟩,⟨(R Z2320 u46 46),(R Z6100 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3211,(R (R Z6998 u30 30) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z633 78),(R Z4514 u106 106),(R (R Z7842 u64 64) u104 104),(R u78 Z633 78)⟩,⟨(R u91 Z1591 91),Z5555,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2622,Z6370,Z2622,Z2622⟩,⟨Z3471,Z7150,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,(R Z7443 u64 64),(R u65 Z26 65)⟩,⟨(R u86 Z895 86),(R Z4671 u48 48),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u53 Z1881 53),Z5738,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2808 53),(R Z6678 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4077 u15 15),(R (R Z7631 u64 64) u111 111),(R u65 Z214 65)⟩,⟨(R u23 Z1131 23),(R Z5008 u15 15),(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨(R u57 Z2102 57),(R Z5839 u48 48),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2956 57),(R (R Z6845 u30 30) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4388,(R (R (R Z7756 u30 30) u104 104) u111 111),(R Z461 u14 14)⟩,⟨(R u91 Z1379 91),(R Z5381 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,Z6163,Z2388,Z2388⟩,⟨Z3298,(R (R Z7033 u46 46) u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u78 Z686 78),Z4545,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1680,Z5577,Z1680,Z1680⟩,⟨Z2672,(R Z6426 u104 104),Z2672,Z2672⟩,⟨Z3543,(R Z7198 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R (R Z7475 u46 46) u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),Z4706,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1931,(R (R Z5761 u48 48) u106 106),Z1931,Z1931⟩,⟨Z2859,(R Z6725 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z281,(R (R Z4095 u15 15) u48 48),(R Z7663 u46 46),Z281⟩,⟨(R u23 Z1189 23),(R Z5027 u15 15),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z2190,Z5868,Z2190,Z2190⟩,⟨(R u124 Z3095 124),(R (R Z6882 u64 64) u111 111),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z541,Z4415,(R Z7781 u64 64),Z541⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5414,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6234,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3353,Z7082,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4564 u48 48) u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1744,(R Z5668 u106 106),Z1744,Z1744⟩,⟨(R u124 Z2709 124),(R Z6494 u30 30),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3616,(R (R Z7256 u30 30) u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3868,Z7514,(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),(R Z4943 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1982,(R Z5785 u106 106),Z1982,Z1982⟩,⟨(R Z2909 u104 104),Z6762,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4273 u106 106),(R Z7683 u46 46),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5047 u15 15),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2240 u111 111) u123 123),Z5999,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6951,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4483,(R (R Z7814 u46 46) u64 64),(R u68 Z586 68)⟩,⟨Z1498,Z5537,Z1498,Z1498⟩,⟨Z2579,Z6302,Z2579,Z2579⟩,⟨Z3413,(R Z7124 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R Z756 u111 111),(R Z4596 u48 48),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1797,(R Z5689 u48 48),Z1797,Z1797⟩,⟨(R u117 Z2738 117),(R (R Z6556 u30 30) u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3683,(R Z7347 u104 104),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R Z7417 u104 104),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z4649 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1837 4),Z5721,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2780 117),(R Z6638 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3954,Z7576,(R u1 Z176 1)⟩,⟨(R u86 Z1117 86),(R Z4994 u15 15),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2040,(R Z5819 u48 48),Z2040,Z2040⟩,⟨(R u121 Z2940 121),(R Z6823 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4373,(R Z7728 u46 46),(R u65 Z418 65)⟩,⟨Z1335,Z5359,Z1335,Z1335⟩,⟨Z2330,Z6126,Z2330,Z2330⟩,⟨(R Z3235 u64 64),(R Z7010 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z638,Z4524,(R (R Z7852 u64 64) u111 111),Z638⟩,⟨(R (R Z1603 u87 87) u96 96),Z5561,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2639,(R Z6379 u104 104),Z2639,Z2639⟩,⟨Z3477,(R Z7168 u46 46),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R (R Z7452 u30 30) u64 64),(R u65 Z30 65)⟩,⟨(R u86 Z908 86),Z4676,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u117 Z1900 117),Z5743,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2818 53),(R (R Z6690 u46 46) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z228,(R (R Z4081 u15 15) u106 106),Z7641,Z228⟩,⟨(R u23 Z1137 23),(R (R Z5013 u15 15) u106 106),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u121 Z2126 121),(R Z5845 u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2977 121),(R Z6855 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4393 u48 48),(R (R Z7762 u30 30) u64 64),(R u78 Z478 78)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5390 u48 48),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2395 u106 106),Z6178,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u124 Z3307 124),Z7042,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u78 Z690 78),Z4552,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1698 65),Z5583,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2691 u60 60),Z6442,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3570,Z7227,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,(R Z7484 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),Z4715,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1948 u46 46),(R Z5766 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2880 u64 64),Z6734,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z311,(R Z4102 u15 15),(R Z7667 u104 104),Z311⟩,⟨(R u86 Z1221 86),(R Z5032 u15 15),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2198,Z5958,Z2198,Z2198⟩,⟨(R u124 (R Z3099 u123 123) 124),Z6899,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4419,(R (R Z7791 u46 46) u111 111),(R u4 Z554 4)⟩,⟨Z1464,Z5523,Z1464,Z1464⟩,⟨(R Z2506 u104 104),Z6258,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3372,(R Z7091 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z733,(R Z4570 u106 106),Z733,Z733⟩,⟨(R Z1762 u106 106),Z5674,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2722 53),(R Z6510 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3629,(R (R Z7279 u46 46) u104 104),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,(R (R Z7530 u30 30) u64 64),(R u68 Z160 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z4950 u15 15),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1995,Z5794,Z1995,Z1995⟩,⟨(R u57 Z2916 57),Z6781,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4281,(R Z7688 u30 30),(R u4 Z351 4)⟩,⟨Z1288,(R Z5053 u15 15),Z1288,Z1288⟩,⟨(R Z2266 u60 60),(R Z6014 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6964,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4490,(R Z7821 u104 104),(R u68 Z592 68)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5542 u106 106),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2583,Z6319,Z2583,Z2583⟩,⟨Z3420,(R Z7129 u30 30),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z785 78),Z4605,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1805,Z5694,Z1805,Z1805⟩,⟨(R u117 Z2742 117),(R (R Z6568 u30 30) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3690,(R Z7366 u46 46),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R Z7428 u104 104),(R u1 Z17 1)⟩,⟨Z864,(R Z4656 u48 48),Z864,Z864⟩,⟨(R u68 Z1854 68),Z5728,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),(R Z6652 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3970,(R (R Z7593 u30 30) u46 46),(R u1 Z186 1)⟩,⟨(R u86 Z1122 86),(R Z5000 u15 15),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2053,Z5826,Z2053,Z2053⟩,⟨(R u121 Z2944 121),Z6831,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4378,(R (R Z7740 u30 30) u64 64),(R u65 Z427 65)⟩,⟨Z1339,Z5367,Z1339,Z1339⟩,⟨(R Z2345 u111 111),Z6139,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3259 u123 123),(R Z7018 u46 46),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z651,(R Z4528 u48 48),Z651,Z651⟩,⟨(R u32 Z1623 32),(R Z5566 u48 48),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2660 u123 123),(R Z6398 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3493,Z7176,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R Z7457 u46 46),(R u65 Z34 65)⟩,⟨(R u23 Z930 23),Z4686,(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R u117 Z1909 117),Z5752,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6702 u111 111),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4086 u15 15),(R (R Z7649 u30 30) u111 111),(R (R Z254 u14 14) u22 22)⟩,⟨(R u23 Z1147 23),(R (R Z5017 u15 15) u106 106),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨Z2151,(R Z5852 u48 48),Z2151,Z2151⟩,⟨(R u57 Z3011 57),Z6861,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4398,(R (R (R Z7767 u30 30) u64 64) u111 111),(R Z515 u15 15)⟩,⟨Z1394,(R Z5397 u48 48),Z1394,Z1394⟩,⟨Z2418,Z6206,Z2418,Z2418⟩,⟨Z3321,Z7070,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z694 78),(R Z4556 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨(R u124 Z2697 124),(R Z6454 u30 30),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3591,(R Z7237 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,Z7492,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),Z4729,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1971 u104 104),(R (R Z5770 u48 48) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2885 u64 64),(R Z6744 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z329,(R Z4114 u15 15),(R Z7672 u64 64),Z329⟩,⟨(R u57 Z1242 57),(R (R Z5037 u15 15) u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z5974,Z2215,Z2215⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z6916 u64 64),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4472,(R Z7797 u104 104),(R u4 Z561 4)⟩,⟨(R Z1471 u30 30),Z5527,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6274,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3378,Z7107,Z3378,Z3378⟩⟩,⟨⟨Z739,(R Z4582 u106 106),Z739,Z739⟩,⟨Z1770,Z5679,Z1770,Z1770⟩,⟨(R u53 Z2726 53),(R Z6532 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3645,(R Z7292 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3880,(R Z7535 u46 46),(R u68 Z164 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4969 u15 15) u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2016,(R Z5798 u48 48),Z2016,Z2016⟩,⟨(R u57 Z2920 57),(R Z6789 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4290,Z7697,(R u68 Z365 68)⟩,⟨(R Z1311 u30 30),(R Z5330 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2276 124),(R Z6028 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z6975,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4498,(R (R Z7831 u64 64) u111 111),(R (R Z620 u14 14) u15 15)⟩,⟨(R u86 Z1544 86),(R Z5546 u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2602,(R Z6334 u46 46),Z2602,Z2602⟩,⟨Z3427,Z7137,Z3427,Z3427⟩⟩,⟨⟨Z793,Z4616,Z793,Z793⟩,⟨Z1815,Z5700,Z1815,Z1815⟩,⟨(R u117 Z2747 117),Z6582,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3707,(R (R Z7387 u64 64) u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7436,(R u65 Z22 65)⟩,⟨(R Z887 u22 22),(R Z4667 u48 48),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1865 u104 104),(R Z5733 u48 48),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6666 u104 104),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4059 u15 15),(R Z7615 u111 111),(R u65 Z206 65)⟩,⟨(R u86 Z1126 86),(R Z5004 u15 15),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u57 Z2086 57),Z5833,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),(R Z6838 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z436,(R Z4384 u106 106),(R (R Z7750 u30 30) u46 46),Z436⟩,⟨(R u91 Z1372 91),(R (R Z5375 u48 48) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2377,Z6150,Z2377,Z2377⟩,⟨(R u124 Z3291 124),(R (R Z7026 u64 64) u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4536,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5571 u48 48),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2666,(R Z6410 u30 30),Z2666,Z2666⟩,⟨Z3536,Z7190,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,(R Z7467 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u87 87),Z4693,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1917 117),(R Z5756 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2843 117),Z6716,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4090 u15 15),(R Z7659 u64 64),(R u86 Z264 86)⟩,⟨(R u23 Z1154 23),(R (R Z5022 u15 15) u48 48),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2160,Z5859,Z2160,Z2160⟩,⟨(R u124 Z3091 124),(R (R Z6873 u64 64) u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u91 Z531 91),Z4406,(R Z7772 u46 46),(R u91 Z531 91)⟩,⟨(R u91 Z1422 91),(R Z5402 u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2493,(R Z6222 u111 111),Z2493,Z2493⟩,⟨Z3339,Z7077,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z698 78),(R Z4560 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1726,(R Z5664 u106 106),Z1726,Z1726⟩,⟨(R u124 Z2703 124),Z6474,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3596,(R Z7250 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,Z7504,(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R Z4938 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1975,(R Z5778 u106 106),Z1975,Z1975⟩,⟨Z2903,Z6750,Z2903,Z2903⟩⟩,⟨⟨Z334,(R Z4120 u15 15),(R Z7676 u104 104),Z334⟩,⟨(R u121 Z1268 121),(R Z5042 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,Z5986,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6938,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4477,(R (R Z7804 u46 46) u104 104),(R u68 Z574 68)⟩,⟨Z1476,(R Z5532 u106 106),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6290 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,(R Z7114 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z748,(R Z4588 u106 106),Z748,Z748⟩,⟨Z1787,Z5685,Z1787,Z1787⟩,⟨(R u53 Z2734 53),(R Z6542 u30 30),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3672,(R Z7319 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3884,(R Z7545 u64 64),(R u68 Z168 68)⟩,⟨(R u86 Z1104 86),(R Z4973 u15 15),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z2026 u104 104),Z5806,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2927 57),Z6794,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4298,(R Z7704 u64 64),(R u68 Z377 68)⟩,⟨Z1319,Z5338,Z1319,Z1319⟩,⟨(R Z2290 u106 106),(R Z6077 u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3206,(R Z6981 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z628 78),Z4510,(R (R (R Z7837 u46 46) u104 104) u111 111),(R u78 Z628 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5551,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2609,Z6350,Z2609,Z2609⟩,⟨Z3445,(R Z7144 u64 64),Z3445,Z3445⟩⟩,⟨⟨Z811,Z4629,Z811,Z811⟩,⟨(R u4 Z1822 4),Z5707,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),Z6610,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3715,(R Z7397 u64 64),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34868 ok34868)
