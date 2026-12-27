import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s26120 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119861129830486) (lf 155655) (lf 155655)) (node (lf 3959808043) (lf 126458468597862) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 999906878945787918) (lf 1728595) (lf 1728595)) (lf 2056379)) (node (node (lf 10403045515) (lf 119859250151470) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286613) (lf 125359358935140) (lf 33538930286613) (lf 33538930286613)) (node (lf 140202833862875) (lf 999906879482658838) (lf 140202833862875) (lf 140202833862875)) (lf 3375413)) (node (node (lf 5838921751) (lf 119860459110452) (lf 5838921751) (lf 5838921751)) (node (lf 1414163272303001626) (lf 124809469263908) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 66527500754985) (lf 6936804525309719674918) (lf 66527500754985) (lf 66527500754985)) (lf 3187075)) (node (node (lf 1318945) (lf 8855473083357955145782) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 6051198665889813790732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577312605488510992464) (lf 999907982081310788) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1144013270325116980))) (node (node (node (lf 1597587) (lf 126458468032614) (lf 1597587) (lf 1597587)) (node (lf 15906250917) (lf 1144046260438679664) (lf 15906250917) (lf 15906250917)) (node (lf 1761367) (lf 7231817312605183361044) (lf 1761367) (lf 1761367)) (lf 9445881521099734106334)) (node (node (lf 79174434898054) (lf 125351037091886) (lf 79174434898054) (lf 79174434898054)) (node (lf 134702322458773) (lf 1022395190134030348) (lf 134702322458773) (lf 134702322458773)) (node (lf 141302345441441) (lf 1153009475872096282) (lf 141302345441441) (lf 141302345441441)) (lf 3375425)) (node (node (lf 3825410069) (lf 1080983769416859700) (lf 3825410069) (lf 3825410069)) (node (lf 12685107381) (lf 140754334122032) (lf 12685107381) (lf 12685107381)) (node (lf 893027) (lf 1153035865627951152) (lf 893027) (lf 893027)) (lf 9060335621)) (node (node (lf 11342749859) (lf 123157785198650) (lf 11342749859) (lf 11342749859)) (node (lf 14564270279) (lf 7969885229540465754124) (lf 14564270279) (lf 14564270279)) (node (lf 8892402629997261095088) (lf 1153049061915164752) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 100064484589622))) (node (node (node (lf 1171591) (lf 1035953267681312868) (lf 1171591) (lf 1171591)) (node (lf 61026049777679) (lf 139646433427534) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976533143) (lf 122058542579732) (lf 122609976533143) (lf 122609976533143)) (lf 3227913)) (node (node (lf 10805715087) (lf 131956428636206) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091735) (lf 140752723230734) (lf 105015777091735) (lf 105015777091735)) (node (lf 13134568226422340206628) (lf 1153012774809681952) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3514795)) (node (node (lf 1269787) (lf 1144013269855305780) (lf 1269787) (lf 1269787)) (node (lf 175925887369248) (lf 124807724646468) (lf 175925887369248) (lf 175925887369248)) (node (lf 1958059) (lf 999906881764360248) (lf 1958059) (lf 1958059)) (lf 14630838318)) (node (node (lf 88859811120685952419553286) (lf 119859250659386) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 7305586271203111387150) (lf 114912724082885) (lf 114912724082885)) (lf 2023603) (lf 1080966174210916410))) (node (node (node (lf 1646725) (lf 139647037456504) (lf 1646725) (lf 1646725)) (node (lf 3691421747) (lf 1144031961552978006) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509721) (lf 7305631311597431685142) (lf 123709622509721) (lf 123709622509721)) (lf 3227927)) (node (node (lf 14161191059) (lf 981884786404933684) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 1022435873004388378) (lf 3825655861) (lf 3825655861)) (node (lf 108203214782563297027211302) (lf 7674737335355692335136) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3441009)) (node (node (lf 12684894357) (lf 100063611830326) (lf 12684894357) (lf 12684894357)) (node (lf 125907840311491) (lf 1022435876628267088) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 1153035866433257532) (lf 1957999) (lf 1957999)) (lf 112162266718260)) (node (node (lf 7046766629) (lf 14631403598) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 7305658328797149446158) (lf 1712209) (lf 1712209)) (lf 7986798679) (lf 13691297912)))) (node (node (node (node (lf 1138821) (lf 1035945571099918422) (lf 1138821) (lf 1138821)) (node (lf 1532075) (lf 125359359623268) (lf 1532075) (lf 1532075)) (node (lf 14430134419) (lf 999913476015652878) (lf 14430134419) (lf 14430134419)) (lf 210015244697710)) (node (node (lf 13624369291) (lf 102262634922030) (lf 13624369291) (lf 13624369291)) (node (lf 11363464596172608782356) (lf 131956428701808) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1144037465621479638) (lf 7969930271034297679894) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3408183)) (node (node (lf 118209782145171) (lf 1144026467618766900) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276699) (lf 124807321796646) (lf 105015911276699) (lf 105015911276699)) (node (lf 132506789404901) (lf 1153024869840420902) (lf 132506789404901) (lf 132506789404901)) (lf 3416479)) (node (node (lf 1335331) (lf 9372026953419035902006) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 7674566187574735667212) (lf 4899528773) (lf 4899528773)) (node (lf 141303419363537) (lf 140752388128836) (lf 141303419363537) (lf 141303419363537)) (lf 112162400952374))) (node (node (node (lf 172037) (lf 14630822008) (lf 172037) (lf 172037)) (node (lf 12684927117) (lf 1080981565829988430) (lf 12684927117) (lf 12684927117)) (node (lf 12618104419557713788998) (lf 999887088138846228) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9408965512754617893054)) (node (node (lf 1187857) (lf 139646433083438) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 1022431474018287628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1153045214564909216) (lf 972881983452151834) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3547567)) (node (node (lf 5973155865) (lf 1035951071677956148) (lf 5973155865) (lf 5973155865)) (node (lf 140200551866551) (lf 1022424879901212728) (lf 140200551866551) (lf 140200551866551)) (node (lf 909355) (lf 1153049059767681072) (lf 909355) (lf 909355)) (lf 100064618266670)) (node (node (lf 15369281699) (lf 102262635085882) (lf 15369281699) (lf 15369281699)) (node (lf 15638012101) (lf 1153035863212032012) (lf 15638012101) (lf 15638012101)) (lf 974947) (lf 112162669371450))) (node (node (node (lf 598033) (lf 125352379449351) (lf 598033) (lf 598033)) (node (lf 11142328842871013425166) (lf 1080983771698561110) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8191327264458147414166) (lf 999913476418306068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195149)) (node (node (lf 11879456909) (lf 1080989262411497518) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 1022420479438716948) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705812644005) (lf 855785095008026656) (lf 134705812644005) (lf 134705812644005)) (lf 3457381)) (node (node (lf 14698111115) (lf 8486340043499488362550) (lf 14698111115) (lf 14698111115)) (node (lf 13356277955) (lf 1022425980218163268) (lf 13356277955) (lf 13356277955)) (node (lf 1663147) (lf 7969930289725995352120) (lf 1663147) (lf 1663147)) (lf 126450682675205)) (node (node (lf 819747502366670982) (lf 1080987068354396218) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 936861435992506508) (lf 855768601125404686) (lf 936861435992506508) (lf 936861435992506508)) (lf 1728691) (lf 117661435486294))) (node (node (node (lf 1384601) (lf 123157382332462) (lf 1384601) (lf 1384601)) (node (lf 3959840787) (lf 15034171512) (lf 3959840787) (lf 3959840787)) (node (lf 119311374549144) (lf 999895884366217238) (lf 119311374549144) (lf 119311374549144)) (lf 3178789)) (node (node (lf 12013756563) (lf 9371765743541136310324) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 1022420480244023328) (lf 8120639529) (lf 8120639529)) (node (lf 131407143297191) (lf 1153035864554209312) (lf 131407143297191) (lf 131407143297191)) (lf 3359091)) (node (node (lf 87971266199692) (lf 963870383869182006) (lf 87971266199692) (lf 87971266199692)) (node (lf 1026930679425286276) (lf 1044959922616074328) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584210991) (lf 140752388063292) (lf 7584210991) (lf 7584210991)) (lf 119858848129076)) (node (node (lf 11342766245) (lf 131955086458958) (lf 11342766245) (lf 11342766245)) (node (lf 12396716465226540187664) (lf 1153018271159943182) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17114783959) (lf 117656804573262)))) (node (node (node (node (lf 1138823) (lf 15034171397) (lf 1138823) (lf 1138823)) (node (lf 11879669925) (lf 1035953272311824484) (lf 11879669925) (lf 11879669925)) (node (lf 729171) (lf 1044957168870948878) (lf 729171) (lf 729171)) (lf 210015244697710)) (node (node (lf 147335430619140) (lf 14631403566) (lf 147335430619140) (lf 147335430619140)) (node (lf 101716973740181) (lf 9371981942711529554020) (lf 101716973740181) (lf 101716973740181)) (node (lf 123710025179345) (lf 1153040261929697302) (lf 123710025179345) (lf 123710025179345)) (lf 3277113)) (node (node (lf 963870386017198214) (lf 98964100202548) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150619963546) (lf 140752723427366) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 132506789388457) (lf 1153040263003439142) (lf 132506789388457) (lf 132506789388457)) (lf 3359103)) (node (node (lf 12013838499) (lf 119860459159610) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 1153018271025725452) (lf 5436416069) (lf 5436416069)) (node (lf 141303419347153) (lf 999917877820325958) (lf 141303419347153) (lf 141303419347153)) (lf 119858982346806))) (node (node (node (lf 1220741) (lf 126458870685798) (lf 1220741) (lf 1220741)) (node (lf 846773498378748044) (lf 131956025983054) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 119311441748119) (lf 7231952420594004721684) (lf 119311441748119) (lf 119311441748119)) (lf 141304291786976)) (node (node (lf 5435957263) (lf 1080981565829988398) (lf 5435957263) (lf 5435957263)) (node (lf 31339772698647) (lf 1022413881966198798) (lf 31339772698647) (lf 31339772698647)) (node (lf 843875) (lf 1153030366593335322) (lf 843875) (lf 843875)) (lf 3244369)) (node (node (lf 14563877015) (lf 8486529193584326639668) (lf 14563877015) (lf 14563877015)) (node (lf 17047216314) (lf 140749837197368) (lf 17047216314) (lf 17047216314)) (node (lf 1958125) (lf 999902483717783608) (lf 1958125) (lf 1958125)) (lf 13691297838)) (node (node (lf 125906229469349) (lf 8486466146488078221370) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262142083443769540) (lf 1153049057351761932) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 679987) (lf 119859250765882))) (node (node (node (lf 1106053) (lf 1080990363466727526) (lf 1106053) (lf 1106053)) (node (lf 7583703087) (lf 1080987070233444438) (lf 7583703087) (lf 7583703087)) (node (lf 9076798001593970114710) (lf 1153049057888632852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326221)) (node (node (lf 14027202705) (lf 126451891093550) (lf 14027202705) (lf 14027202705)) (node (lf 135801968320663) (lf 1044959918052671508) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003074085041039229092) (lf 1153024869437767712) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457383)) (node (node (lf 981886983751221386) (lf 963882482657837110) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 1044959921273897028) (lf 14161600707) (lf 14161600707)) (node (lf 925805) (lf 140752388030520) (lf 925805) (lf 925805)) (lf 131950455947310)) (node (node (lf 1035927981061849222) (lf 8855464078357723643962) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062963875027648652) (lf 1153006176531857422) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2023543) (lf 15034056839))) (node (node (node (lf 1138699) (lf 112162400288814) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 125358956281956) (lf 12148170899) (lf 12148170899)) (node (lf 122610245001371) (lf 999900282412793878) (lf 122610245001371) (lf 122610245001371)) (lf 3309861)) (node (node (lf 10182836929063844724740) (lf 981886985428222004) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107974297) (lf 1022435873407041568) (lf 101717107974297) (lf 101717107974297)) (node (lf 8781695141208057757862) (lf 140752387833888) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539315)) (node (node (lf 103364831641740) (lf 1080983769551077430) (lf 103364831641740) (lf 103364831641740)) (node (lf 47834058006599) (lf 17181728990) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735119) (lf 122059079794758) (lf 8523735119) (lf 8523735119)) (lf 1035926877187244037)) (node (node (lf 11879653541) (lf 123159665279062) (lf 11879653541) (lf 11879653541)) (node (lf 132506252353741) (lf 1153022669206519822) (lf 132506252353741) (lf 132506252353741)) (lf 16577650871) (lf 125353386082382)))) (node (node (node (node (lf 1204363) (lf 125358956388452) (lf 1204363) (lf 1204363)) (node (lf 11476967565) (lf 1080990368097239142) (lf 11476967565) (lf 11476967565)) (node (lf 729109) (lf 7231799298206673846292) (lf 729109) (lf 729109)) (lf 141304358887615)) (node (node (lf 1187981) (lf 131955086458926) (lf 1187981) (lf 1187981)) (node (lf 101716973625493) (lf 1080990362460094566) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025113761) (lf 855771900465643546) (lf 123710025113761) (lf 123710025113761)) (lf 3473723)) (node (node (lf 2214797335) (lf 963869284357554228) (lf 2214797335) (lf 2214797335)) (node (lf 4094124085) (lf 1022431476434206768) (lf 4094124085) (lf 4094124085)) (node (lf 1049465172316979368) (lf 140750240481328) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473791)) (node (node (lf 1351717) (lf 1080976073238118458) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 1153022669072302092) (lf 7047094345) (lf 7047094345)) (node (lf 132506789224625) (lf 999917878491414608) (lf 132506789224625) (lf 132506789224625)) (lf 1080963973643681797))) (node (node (node (lf 122887) (lf 15033491576) (lf 122887) (lf 122887)) (node (lf 1062952877562298508) (lf 15033368654) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 119311441649815) (lf 7969840197942238478356) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 3288604689) (lf 126458467762222) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 1022431474152505358) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1859747) (lf 1153049058291286042) (lf 1859747) (lf 1859747)) (lf 3424599)) (node (node (lf 12416458905) (lf 1035926878395613236) (lf 12416458905) (lf 12416458905)) (node (lf 4094042145) (lf 1022435875286089788) (lf 4094042145) (lf 4094042145)) (node (lf 1941675) (lf 122058542874680) (lf 1941675) (lf 1941675)) (lf 117656804573230)) (node (node (lf 56628540203047) (lf 123159933567034) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 999880490666328078) (lf 13758980235) (lf 13758980235)) (lf 2007251) (lf 1026922978682372154))) (node (node (node (lf 1646727) (lf 1144040758250029158) (lf 1646727) (lf 1646727)) (node (lf 16174686377) (lf 8855473100950141190230) (lf 16174686377) (lf 16174686377)) (node (lf 5973401625) (lf 999883789738131478) (lf 5973401625) (lf 5973401625)) (lf 3277077)) (node (node (lf 1812111379) (lf 6863008549512073887796) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 1022435872735952918) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892455) (lf 7305793446681575456800) (lf 1892455) (lf 1892455)) (lf 3457387)) (node (node (lf 10403094669) (lf 112162400829494) (lf 10403094669) (lf 10403094669)) (node (lf 6778593349) (lf 124809469542470) (lf 6778593349) (lf 6778593349)) (node (lf 1974509) (lf 140750240579644) (lf 1974509) (lf 1974509)) (lf 819754097153851444)) (node (node (lf 3825541159) (lf 9371981919621785370682) (lf 3825541159) (lf 3825541159)) (node (lf 43435743043599) (lf 7674566188674247294990) (lf 43435743043599) (lf 43435743043599)) (lf 8121147447) (lf 126457528492134))) (node (node (node (lf 5033385995) (lf 1080963973643681838) (lf 5033385995) (lf 5033385995)) (node (lf 12550824099) (lf 1144040763820064870) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331803290) (lf 972881983183716374) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326247)) (node (node (lf 810731505810817156) (lf 837768494790950964) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717040758936) (lf 140752723378208) (lf 101717040758936) (lf 101717040758936)) (node (lf 62129454243941) (lf 1153024869706203172) (lf 62129454243941) (lf 62129454243941)) (lf 3424633)) (node (node (lf 1812127759) (lf 1144037462869262390) (lf 1812127759) (lf 1812127759)) (node (lf 56630687948871) (lf 7674485122781442850828) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114734831) (lf 122060287754328) (lf 17114734831) (lf 17114734831)) (lf 1080962875676033076)) (node (node (lf 15637815465) (lf 117661435363414) (lf 15637815465) (lf 15637815465)) (node (lf 1008921229187940496) (lf 972881982646845454) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1693419988264353848) (lf 8926462030))))) (node (node (node (node (node (lf 155659) (lf 123159664697430) (lf 155659) (lf 155659)) (node (lf 3154468875) (lf 131956026736752) (lf 3154468875) (lf 3154468875)) (node (lf 712787) (lf 1153029266276384782) (lf 712787) (lf 712787)) (lf 892989)) (node (node (lf 11476787339) (lf 123157785034798) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 1144039664711090276) (lf 31339638464533) (lf 31339638464533)) (node (lf 140202833862871) (lf 7969885235038023893014) (lf 140202833862871) (lf 140202833862871)) (lf 3424565)) (node (node (lf 84023517546404981246148614) (lf 123158993993780) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414163272302936090) (lf 1044959919126413348) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 66528037642341) (lf 7231952430489609371686) (lf 66528037642341) (lf 66528037642341)) (lf 3219847)) (node (node (lf 15100813465) (lf 1035927977907241014) (lf 15100813465) (lf 15100813465)) (node (lf 1035945575462789254) (lf 7231790286609372577804) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13577312605488510992432) (lf 8560181070686570725444) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1144013270459334708))) (node (node (node (lf 1597603) (lf 131956026155120) (lf 1597603) (lf 1597603)) (node (lf 12685025421) (lf 139651667968120) (lf 12685025421) (lf 12685025421)) (node (lf 48934106587159) (lf 7969687075554907602964) (lf 48934106587159) (lf 48934106587159)) (lf 9445881521099734106302)) (node (node (lf 79174434898054) (lf 126450682937390) (lf 79174434898054) (lf 79174434898054)) (node (lf 6936804533563976614036) (lf 1022413881831981068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 141302345375905) (lf 1153018271965249562) (lf 141302345375905) (lf 141302345375905)) (lf 3408193)) (node (node (lf 5972893717) (lf 119858848006196) (lf 5972893717) (lf 5972893717)) (node (lf 12685107381) (lf 846777891659677752) (lf 12685107381) (lf 12685107381)) (node (lf 893003) (lf 999917876343930928) (lf 893003) (lf 893003)) (lf 126452897726469)) (node (node (lf 99517145063587) (lf 1026922976333381690) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638012103) (lf 1153030365653811212) (lf 15638012103) (lf 15638012103)) (node (lf 9445818464107209818288) (lf 140752388292696) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 100064618807350))) (node (node (node (lf 1237127) (lf 1080989263820882020) (lf 1237127) (lf 1237127)) (node (lf 11142049619144025096206) (lf 123159933796438) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 135804653068439) (lf 140750240251924) (lf 135804653068439) (lf 135804653068439)) (lf 3260681)) (node (node (lf 11879456911) (lf 15033368622) (lf 11879456911) (lf 11879456911)) (node (lf 135802505339063) (lf 140754333843470) (lf 135802505339063) (lf 135802505339063)) (node (lf 13134568224772871192612) (lf 999895885037305888) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3375461)) (node (node (lf 12550627475) (lf 918836590779252790) (lf 12550627475) (lf 12550627475)) (node (lf 175925618933792) (lf 15235530942) (lf 175925618933792) (lf 175925618933792)) (node (lf 1859787) (lf 1153029269094957112) (lf 1859787) (lf 1859787)) (lf 15033491502)) (node (node (lf 100616656707747) (lf 1144034164602814522) (lf 100616656707747) (lf 100616656707747)) (node (lf 112713566560397) (lf 7969669057857863204878) (lf 112713566560397) (lf 112713566560397)) (lf 2056419) (lf 102263507845178))) (node (node (node (lf 1253521) (lf 837768490630152238) (lf 1253521) (lf 1253521)) (node (lf 3959857203) (lf 125359359737956) (lf 3959857203) (lf 3959857203)) (node (lf 123159866687688) (lf 999887088273063958) (lf 123159866687688) (lf 123159866687688)) (lf 3277079)) (node (node (lf 10403111059) (lf 1008906384169156660) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 140752723329050) (lf 66524279136309) (lf 66524279136309)) (node (lf 131407277777095) (lf 999907979665391648) (lf 131407277777095) (lf 131407277777095)) (lf 3457393)) (node (node (lf 12684894349) (lf 981902378725457974) (lf 12684894349) (lf 12684894349)) (node (lf 125907840344261) (lf 124809469624400) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584211047) (lf 999917877149237308) (lf 7584211047) (lf 7584211047)) (lf 98964972617780)) (node (node (lf 3825606697) (lf 15034056782) (lf 3825606697) (lf 3825606697)) (node (lf 62127843434513) (lf 1153012773601722382) (lf 62127843434513) (lf 62127843434513)) (lf 7986798647) (lf 13691314296)))) (node (node (node (node (lf 1204357) (lf 1080981567239487574) (lf 1204357) (lf 1204357)) (node (lf 1400971) (lf 126458871251046) (lf 1400971) (lf 1400971)) (node (lf 14698569923) (lf 1153035863346249742) (lf 14698569923) (lf 14698569923)) (lf 210015244697710)) (node (node (lf 7453250302387237781643) (lf 1144016568389681198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363464594523139899412) (lf 1144046261780856944) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 139653010940122) (lf 999913476552523798) (lf 139653010940122) (lf 139653010940122)) (lf 3424567)) (node (node (lf 819738705199775878) (lf 119858847662132) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911211163) (lf 1022424878693253158) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108608659657) (lf 140750240399398) (lf 128108608659657) (lf 128108608659657)) (lf 3441021)) (node (node (lf 2617548835) (lf 1144014369366933558) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 999887087601975308) (lf 5436416071) (lf 5436416071)) (node (lf 141303419363505) (lf 1153049061109858372) (lf 141303419363505) (lf 141303419363505)) (lf 100064618463286))) (node (node (node (lf 303109) (lf 14630838392) (lf 303109) (lf 303109)) (node (lf 15906349221) (lf 15034171470) (lf 15906349221) (lf 15906349221)) (node (lf 12618104419557713788950) (lf 1153018271562596372) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 141304358904033)) (node (node (lf 1140973581) (lf 119861129429038) (lf 1140973581) (lf 1140973581)) (node (lf 9002857884217955877012) (lf 1022399588314824718) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1153045214564843680) (lf 122058542628890) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227973)) (node (node (lf 10268893333) (lf 1080987067951743028) (lf 10268893333) (lf 10268893333)) (node (lf 12819316918) (lf 1022431476971077688) (lf 12819316918) (lf 12819316918)) (node (lf 811051) (lf 855787295641927736) (lf 811051) (lf 811051)) (lf 102263507337262)) (node (node (lf 125906229436579) (lf 1144016568389845050) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564335817) (lf 8560262104693537964044) (lf 14564335817) (lf 14564335817)) (lf 974931) (lf 112162669387834))) (node (node (node (lf 598041) (lf 125353386246244) (lf 598041) (lf 598041)) (node (lf 11142328842320922066958) (lf 119861129707606) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9076798002144061571222) (lf 1153035863748902932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244301)) (node (node (lf 14026940557) (lf 125352379449390) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 1022424877485293588) (lf 100617327796375) (lf 100617327796375)) (node (lf 128108474179749) (lf 999900283083882528) (lf 128108474179749) (lf 128108474179749)) (lf 3359079)) (node (node (lf 14698373275) (lf 8855274924974350483510) (lf 14698373275) (lf 14698373275)) (node (lf 13624713411) (lf 1022431477776384068) (lf 13624713411) (lf 13624713411)) (node (lf 9224444023323630321834) (lf 999913478834225208) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 126452763508782)) (node (node (lf 1035920284480454790) (lf 123157785542714) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707800064226900869260) (lf 7231817309306648477710) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9224480056518695862450) (lf 14631403653))) (node (node (node (lf 1646745) (lf 1080962874132037678) (lf 1646745) (lf 1646745)) (node (lf 12282405043) (lf 139653010899070) (lf 12282405043) (lf 12282405043)) (node (lf 1008925627905540248) (lf 1153018271696814102) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3195173)) (node (node (lf 14161240211) (lf 918836590645035060) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 124807321747488) (lf 8120639513) (lf 8120639513)) (node (lf 135805189808295) (lf 999917875270189088) (lf 135805189808295) (lf 135805189808295)) (lf 3391859)) (node (node (lf 103364831690900) (lf 123159933534262) (lf 103364831690900) (lf 103364831690900)) (node (lf 1026932878448541828) (lf 140751984681048) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523735143) (lf 1153049060572987452) (lf 8523735143) (lf 8523735143)) (lf 123157382996020)) (node (node (lf 11879653543) (lf 13691191374) (lf 11879653543) (lf 11879653543)) (node (lf 1513271052884049936) (lf 6936804512115580141582) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 17114783927) (lf 14630821966)))) (node (node (node (node (lf 1204359) (lf 15034171525) (lf 1204359) (lf 1204359)) (node (lf 12685025451) (lf 1080989268585611364) (lf 12685025451) (lf 12685025451)) (node (lf 5973368853) (lf 140752387686414) (lf 5973368853) (lf 5973368853)) (lf 141304358953183)) (node (node (lf 147335631970308) (lf 15034056750) (lf 147335631970308) (lf 147335631970308)) (node (lf 103916265447589) (lf 1080989262948466788) (lf 103916265447589) (lf 103916265447589)) (node (lf 141302345490649) (lf 1044957169407819798) (lf 141302345490649) (lf 141302345490649)) (lf 3359035)) (node (node (lf 963870385950048390) (lf 981902378591240244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224218816401005428890) (lf 1022418282294476848) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1080992019110461640) (lf 140752387883046) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3383707)) (node (node (lf 11476983971) (lf 123158994042938) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 855785093665849356) (lf 5973286981) (lf 5973286981)) (node (lf 132507057660081) (lf 1153040265150922822) (lf 132507057660081) (lf 132507057660081)) (lf 123157517230134))) (node (node (node (lf 1351813) (lf 131956428808304) (lf 1351813) (lf 1351813)) (node (lf 1062952877965000868) (lf 14630715470) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 122610110881991) (lf 7969822183543728963604) (lf 122610110881991) (lf 122610110881991)) (lf 17248944352)) (node (node (lf 2214731789) (lf 117655797940270) (lf 2214731789) (lf 2214731789)) (node (lf 11437512781245968695334) (lf 1022418280012775438) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1876195) (lf 1153035864151556122) (lf 1876195) (lf 1876195)) (lf 3260753)) (node (node (lf 10805780629) (lf 8855464075059188760628) (lf 10805780629) (lf 10805780629)) (node (lf 17047216310) (lf 140752723574840) (lf 17047216310) (lf 17047216310)) (node (lf 1941731) (lf 1153024871048380472) (lf 1941731) (lf 1941731)) (lf 13691314222)) (node (node (lf 15369412773) (lf 8855401027962940342330) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 5682263785514463297550) (lf 1663051) (lf 1663051)) (lf 1666396739890462770) (lf 119859250782266))) (node (node (node (lf 1187975) (lf 126452763656294) (lf 1187975) (lf 1187975)) (node (lf 7583703081) (lf 1144037465016746070) (lf 7583703081) (lf 7583703081)) (node (lf 1777753) (lf 855768601662275606) (lf 1777753) (lf 1777753)) (lf 3178773)) (node (node (lf 7674638256168252850316) (lf 131949449314350) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7010591510958326464662) (lf 140752723279892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8707908163813707907236) (lf 972881983854805024) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3539303)) (node (node (lf 10805797013) (lf 119860459126838) (lf 10805797013) (lf 10805797013)) (node (lf 14161633475) (lf 140752723673156) (lf 14161633475) (lf 14161633475)) (node (lf 893029) (lf 1153049060304551992) (lf 893029) (lf 893029)) (lf 8926461998)) (node (node (lf 1384489) (lf 1026922977675739194) (lf 1384489) (lf 1384489)) (node (lf 44535523139655) (lf 855771899660337166) (lf 44535523139655) (lf 44535523139655)) (lf 8523817079) (lf 125358016864356))) (node (node (node (lf 1006739467) (lf 963870381587218478) (lf 1006739467) (lf 1006739467)) (node (lf 12550856883) (lf 1144039664308437092) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 1153022669743390742) (lf 120410684874907) (lf 120410684874907)) (lf 3162407)) (node (node (lf 10268876947) (lf 1008908583192444980) (lf 10268876947) (lf 10268876947)) (node (lf 101717040857256) (lf 124809469231136) (lf 101717040857256) (lf 101717040857256)) (node (lf 9076843046387410583718) (lf 1153049058693939232) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3252619)) (node (node (lf 2214813719) (lf 119858982223926) (lf 2214813719) (lf 2214813719)) (node (lf 56630151028807) (lf 140753059471464) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523735087) (lf 140750777466950) (lf 8523735087) (lf 8523735087)) (lf 1035926879268028468)) (node (node (lf 12416524453) (lf 1026938376475672662) (lf 12416524453) (lf 12416524453)) (node (lf 123709085556881) (lf 999902480899211278) (lf 123709085556881) (lf 123709085556881)) (lf 66527500640313) (lf 126452897726542)))) (node (node (node (node (lf 1335435) (lf 125358956404836) (lf 1335435) (lf 1335435)) (node (lf 12684976269) (lf 126457528385638) (lf 12684976269) (lf 12684976269)) (node (lf 5973254165) (lf 7969669061156398088212) (lf 5973254165) (lf 5973254165)) (lf 141304358756543)) (node (node (lf 13758505101) (lf 13691191342) (lf 13758505101) (lf 13758505101)) (node (lf 134702591025317) (lf 9372026979807314968678) (lf 134702591025317) (lf 134702591025317)) (node (lf 141302345490593) (lf 7231844337501482516506) (lf 141302345490593) (lf 141302345490593)) (lf 3506491)) (node (node (lf 3825410071) (lf 123159933517876) (lf 3825410071) (lf 3825410071)) (node (lf 499771) (lf 1022435874480783408) (lf 499771) (lf 499771)) (node (lf 1080992019110232232) (lf 999906881227489328) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3506559)) (node (node (lf 10773132748219717271556) (lf 112162669264954) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047159881) (lf 1153024868095590412) (lf 7047159881) (lf 7047159881)) (node (lf 141303419117745) (lf 8560262142076933308496) (lf 141303419117745) (lf 141303419117745)) (lf 1080963975053443126))) (node (node (node (lf 188423) (lf 139653010202750) (lf 188423) (lf 188423)) (node (lf 1062952877964951692) (lf 1080989262411497550) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 135804250415255) (lf 1153024868632461332) (lf 135804250415255) (lf 135804250415255)) (lf 3383707)) (node (node (lf 5436088337) (lf 131956025983022) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 1022435872199081998) (lf 105015777091763) (lf 105015777091763)) (node (lf 1876069) (lf 6125057710773940551712) (lf 1876069) (lf 1876069)) (lf 3473751)) (node (node (lf 14563942553) (lf 9371981916323250487348) (lf 14563942553) (lf 14563942553)) (node (lf 3825606689) (lf 1044959920737026108) (lf 3825606689) (lf 3825606689)) (node (lf 1958115) (lf 1044939579503476792) (lf 1958115) (lf 1958115)) (lf 14630109189)) (node (node (lf 88858040197222780681601030) (lf 1026940574290968634) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 1153002877996924942) (lf 14698504387) (lf 14698504387)) (lf 2007219) (lf 1035930177802911802))) (node (node (node (lf 1187973) (lf 131950321795184) (lf 1187973) (lf 1187973)) (node (lf 16174686353) (lf 1035945570093285462) (lf 16174686353) (lf 16174686353)) (node (lf 8120901657) (lf 1153006177068728342) (lf 8120901657) (lf 8120901657)) (lf 3293461)) (node (node (lf 1812127763) (lf 918834391621746740) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1044959918186889238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 57731273252903) (lf 7674728328156437577760) (lf 57731273252903) (lf 57731273252903)) (lf 3285391)) (node (node (lf 12684845205) (lf 1144026467752984630) (lf 12684845205) (lf 12684845205)) (node (lf 11953940559313576148996) (lf 1044959921408114758) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676941) (lf 7969876248729490063420) (lf 15906676941) (lf 15906676941)) (lf 819754097288069172)) (node (node (lf 7046766631) (lf 1080966173204283450) (lf 7046766631) (lf 7046766631)) (node (lf 12322920481182758551566) (lf 999887087736193038) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8523800679) (lf 126457528508518))) (node (node (node (lf 9597722763) (lf 112162668757038) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 131956026048624) (lf 12550824083) (lf 12550824083)) (node (lf 1126020317460381850) (lf 122058542596118) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359023)) (node (node (lf 1237015) (lf 9371783757939645825076) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 1022420480512458788) (lf 101716906541208) (lf 101716906541208)) (node (lf 66527500755045) (lf 140750240383012) (lf 66527500755045) (lf 66527500755045)) (lf 3449251)) (node (node (lf 157232310468622) (lf 8486529194683838267446) (lf 157232310468622) (lf 157232310468622)) (node (lf 127008023044291) (lf 7969633027961332547596) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114718439) (lf 140751985426520) (lf 17114718439) (lf 17114718439)) (lf 98964972961844)) (node (node (lf 15637881001) (lf 1144031966787518550) (lf 15637881001) (lf 15637881001)) (node (lf 1080978823225868432) (lf 122058542530574) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1693419987324829752) (lf 9060679758))))) (node (node (node (node (node (lf 286739) (lf 123159664713814) (lf 286739) (lf 286739)) (node (lf 3959775267) (lf 14631403640) (lf 3959775267) (lf 3959775267)) (node (lf 14698602707) (lf 999907978457432078) (lf 14698602707) (lf 14698602707)) (lf 25502253116)) (node (node (lf 13624270987) (lf 1035930175722176558) (lf 13624270987) (lf 13624270987)) (node (lf 33538661720085) (lf 126458870562918) (lf 33538661720085) (lf 33538661720085)) (node (lf 140202699612375) (lf 999907978994302998) (lf 140202699612375) (lf 140202699612375)) (lf 3473717)) (node (node (lf 100615582834835) (lf 1080976072835465268) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414162721943142426) (lf 140752723410980) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 62129454227529) (lf 8560118003799113007142) (lf 62129454227529) (lf 62129454227529)) (lf 3375485)) (node (node (lf 15100813457) (lf 9371981917422762115126) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575395639430) (lf 999880490532110348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577312605488510795824) (lf 999913479639531588) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 837769595174993974))) (node (node (node (lf 7158066364012550996100) (lf 131956025982983) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906349233) (lf 119861129429070) (lf 15906349233) (lf 15906349233)) (node (lf 48934106488855) (lf 7231844334202947633172) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099733975230)) (node (node (lf 9664848006) (lf 131948912164910) (lf 9664848006) (lf 9664848006)) (node (lf 9002857885867424759972) (lf 1022418279878557708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1153045214564909264) (lf 1153022670011826202) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3440961)) (node (node (lf 3825475609) (lf 1144034164200161332) (lf 3825475609) (lf 3825475609)) (node (lf 1548475) (lf 1022420481854636088) (lf 1548475) (lf 1548475)) (node (lf 892971) (lf 1153040263674527792) (lf 892971) (lf 892971)) (lf 98964972404782)) (node (node (lf 125905424130211) (lf 1035930175722340410) (lf 125905424130211) (lf 125905424130211)) (node (lf 14027399365) (lf 7969930265536739541004) (lf 14027399365) (lf 14027399365)) (node (lf 9445818464106941382832) (lf 1153049062452035672) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 1144014369836744758))) (node (node (node (lf 1368199) (lf 1080989263955099748) (lf 1368199) (lf 1368199)) (node (lf 11142328842871013457958) (lf 1026940576170016854) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 135804116066455) (lf 1153029266679037972) (lf 135804116066455) (lf 135804116066455)) (lf 3293449)) (node (node (lf 14026940559) (lf 139653010145326) (lf 14026940559) (lf 14026940559)) (node (lf 101717107859607) (lf 1022413882368851988) (lf 101717107859607) (lf 101717107859607)) (node (lf 130307766132933) (lf 1153018272367902752) (lf 130307766132933) (lf 130307766132933)) (lf 3391845)) (node (node (lf 14698111123) (lf 1008908583326662710) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 17181728958) (lf 4765294659) (lf 4765294659)) (node (lf 1859755) (lf 999907981276004408) (lf 1859755) (lf 1859755)) (lf 125353251864622)) (node (node (lf 127005875314855) (lf 1026943872825851962) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724033677) (lf 999881590177972238) (lf 114912724033677) (lf 114912724033677)) (lf 1859795) (lf 102263642062906))) (node (node (node (lf 1384593) (lf 963869282075574318) (lf 1384593) (lf 1384593)) (node (lf 3959873587) (lf 126458871365734) (lf 3959873587) (lf 3959873587)) (node (lf 1008925627905540248) (lf 1153009475603660822) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3359007)) (node (node (lf 12013723795) (lf 8486322028001467220020) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 1022413883174158368) (lf 8120639543) (lf 8120639543)) (node (lf 131407277777063) (lf 1153030366995988512) (lf 131407277777063) (lf 131407277777063)) (lf 3482023)) (node (node (lf 12684796045) (lf 1008923976489680950) (lf 12684796045) (lf 12684796045)) (node (lf 918844288368394372) (lf 1044959922079203408) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523751535) (lf 1153040264479834172) (lf 8523751535) (lf 8523751535)) (lf 98965106835508)) (node (node (lf 7046832169) (lf 125358016593998) (lf 7046832169) (lf 7046832169)) (node (lf 1513254010252492816) (lf 855780695753490446) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 7986667575) (lf 139651668025470)))) (node (node (node (node (lf 1335429) (lf 1080981567373705302) (lf 1335429) (lf 1335429)) (node (lf 12550758563) (lf 15034056824) (lf 12550758563) (lf 12550758563)) (node (lf 14698569875) (lf 999917874062229518) (lf 14698569875) (lf 14698569875)) (lf 25636626550)) (node (node (lf 1155085) (lf 13690847278) (lf 1155085) (lf 1155085)) (node (lf 11363464596172608667668) (lf 139653010145400) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 139653010940118) (lf 1153035863883120662) (lf 139653010940118) (lf 139653010940118)) (lf 3473719)) (node (node (lf 963853893275631750) (lf 123157382545460) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029098) (lf 1022425978204897318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 132506789404841) (lf 1153030367398641702) (lf 132506789404841) (lf 132506789404841)) (lf 3473789)) (node (node (lf 11208532131) (lf 112162668920890) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 1153009474932572172) (lf 5973286983) (lf 5973286983)) (node (lf 132507191877809) (lf 7969930297422576746566) (lf 132507191877809) (lf 132507191877809)) (lf 963870384875814966))) (node (node (node (lf 565253) (lf 139652607549566) (lf 565253) (lf 565253)) (node (lf 15906152589) (lf 125358956118094) (lf 15906152589) (lf 15906152589)) (node (lf 12618104419007622332438) (lf 6936804515414115024916) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17249059056)) (node (node (lf 2214731791) (lf 123159664312366) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424645268) (lf 1022407284896333838) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1153045214162190496) (lf 140750240301082) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3457359)) (node (node (lf 10805780631) (lf 123157382889524) (lf 10805780631) (lf 10805780631)) (node (lf 139650796044470) (lf 1022435875017654328) (lf 139650796044470) (lf 139650796044470)) (node (lf 614443) (lf 7231970454783723536440) (lf 614443) (lf 614443)) (lf 102263641554990)) (node (node (lf 12148088997) (lf 981902378993893434) (lf 12148088997) (lf 12148088997)) (node (lf 15638077641) (lf 1153040261258608652) (lf 15638077641) (lf 15638077641)) (lf 974899) (lf 963872583764852794))) (node (node (node (lf 598057) (lf 1144039658604183652) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 1026943874704900182) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 1153040261795479572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260685)) (node (node (lf 11879587985) (lf 1144039658134208558) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 1022435872601735188) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705543946405) (lf 1153022670414479392) (lf 134705543946405) (lf 134705543946405)) (lf 3408231)) (node (node (lf 120409073868947) (lf 837769594302578742) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 1022435875822960708) (lf 14161584323) (lf 14161584323)) (node (lf 1941613) (lf 1153035866164822072) (lf 1941613) (lf 1941613)) (lf 126452897726510)) (node (node (lf 8486322021408760414342) (lf 1144037463137697850) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062963875027697804) (lf 7305604285601620901902) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16443547829) (lf 14631403655))) (node (node (node (lf 1646761) (lf 1144013269854748718) (lf 1646761) (lf 1646761)) (node (lf 12550840499) (lf 1035953273251348580) (lf 12550840499) (lf 12550840499)) (node (lf 123159866572952) (lf 6936804516513626652694) (lf 123159866572952) (lf 123159866572952)) (lf 3227941)) (node (node (lf 7748434236364146507923) (lf 837768491972378676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94300641405253634983526424) (lf 1022424878290599968) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076870068535266394310) (lf 1153040262600785952) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424627)) (node (node (lf 103364831690892) (lf 1026940574022533174) (lf 103364831690892) (lf 103364831690892)) (node (lf 1026932878649892996) (lf 140752723837016) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927759) (lf 972885284402954308) (lf 7449927759) (lf 7449927759)) (lf 123157383012404)) (node (node (lf 12416524455) (lf 139651667968078) (lf 12416524455) (lf 12416524455)) (node (lf 123709085556937) (lf 855785093800067086) (lf 123709085556937) (lf 123709085556937)) (lf 16577781975) (lf 14630838350)))) (node (node (node (node (lf 1335431) (lf 15034171399) (lf 1335431) (lf 1335431)) (node (lf 11879669901) (lf 125358016757860) (lf 11879669901) (lf 11879669901)) (node (lf 679957) (lf 1153049057485979662) (lf 679957) (lf 679957)) (lf 141304358953151)) (node (node (lf 1155211) (lf 125358016593966) (lf 1155211) (lf 1155211)) (node (lf 103916265447573) (lf 9372026978707803340900) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025179297) (lf 140752387751958) (lf 123710025179297) (lf 123710025179297)) (lf 3391803)) (node (node (lf 1253401) (lf 1008923976355463220) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 1022420481317765168) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1080992019110461608) (lf 1153022671488221232) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408255)) (node (node (lf 12013854883) (lf 1026932877709574202) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 7969822179145682452492) (lf 7047028805) (lf 7047028805)) (node (lf 141303419314385) (lf 140752388145222) (lf 141303419314385) (lf 141303419314385)) (lf 1026920779659116598))) (node (node (node (lf 1613957) (lf 131956428824688) (lf 1613957) (lf 1613957)) (node (lf 1062946280492531852) (lf 125359358771278) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 135804653084887) (lf 1153022669609173012) (lf 135804653084887) (lf 135804653084887)) (lf 3162371)) (node (node (lf 3288473613) (lf 15034171438) (lf 3288473613) (lf 3288473613)) (node (lf 11437512781245968695318) (lf 1022424877082640398) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1892579) (lf 1153040262198132762) (lf 1892579) (lf 1892579)) (lf 3342673)) (node (node (lf 12416393365) (lf 9371972909123995729972) (lf 12416393365) (lf 12416393365)) (node (lf 4094107697) (lf 124807321976892) (lf 4094107697) (lf 4094107697)) (node (lf 2056429) (lf 936853188446388280) (lf 2056429) (lf 2056429)) (lf 9060335662)) (node (node (lf 8412526037914533249156) (lf 963872582892437562) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980291) (lf 7231790287708884205582) (lf 13758980291) (lf 13758980291)) (lf 2023669) (lf 123157785665594))) (node (node (node (lf 1253511) (lf 126452897874022) (lf 1253511) (lf 1253511)) (node (lf 7583703057) (lf 8855464093750886432854) (lf 7583703057) (lf 7583703057)) (node (lf 5973401673) (lf 7231817313704694988822) (lf 5973401673) (lf 5973401673)) (lf 3195157)) (node (node (lf 1204243) (lf 1144046255204073518) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1022420479572934678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003056068993060733092) (lf 122058542678048) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359083)) (node (node (lf 10805797005) (lf 1026932877441138742) (lf 10805797005) (lf 10805797005)) (node (lf 8338874188302428700867) (lf 1022431477910601798) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177957) (lf 972881985733853244) (lf 16175177957) (lf 16175177957)) (lf 9060679726)) (node (node (lf 2751782949) (lf 9371972912422530613306) (lf 2751782949) (lf 2751782949)) (node (lf 44535523139599) (lf 7231844330904412749838) (lf 44535523139599) (lf 44535523139599)) (lf 8121147495) (lf 125358016880740))) (node (node (node (lf 1812045835) (lf 119858981683246) (lf 1812045835) (lf 1812045835)) (node (lf 12282388643) (lf 1080990369036763238) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868874) (lf 999902481436082198) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211559)) (node (node (lf 12147925139) (lf 8486340042399976734772) (lf 12147925139) (lf 12147925139)) (node (lf 101717040857240) (lf 138003608764448) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076870067985174806694) (lf 6789149506826970382372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481)) (node (node (lf 2214813711) (lf 1080987068085960758) (lf 2214813711) (lf 2214813711)) (node (lf 56630687899719) (lf 5903597691702104670220) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449731119) (lf 122059750883408) (lf 7449731119) (lf 7449731119)) (lf 1035926879402246196)) (node (node (lf 15637749925) (lf 1035945575730430038) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353737) (lf 1153024868229808142) (lf 132506252353737) (lf 132506252353737)) (lf 1693419988264484952) (lf 131950321729614)))) (node (node (node (node (lf 1597579) (lf 126458467762181) (lf 1597579) (lf 1597579)) (node (lf 12685025445) (lf 1144040762880540774) (lf 12685025445) (lf 12685025445)) (node (lf 565269) (lf 999881590580625428) (lf 565269) (lf 565269)) (lf 140204310257855)) (node (node (lf 1679501) (lf 139651667968046) (lf 1679501) (lf 1679501)) (node (lf 134702591025301) (lf 1144040757646000230) (lf 134702591025301) (lf 134702591025301)) (node (lf 141302345441489) (lf 7305631313796454940698) (lf 141302345441489) (lf 141302345441489)) (lf 3522875)) (node (node (lf 5972893719) (lf 1026940573888315444) (lf 5972893719) (lf 5972893719)) (node (lf 4094124085) (lf 1044959919931719728) (lf 4094124085) (lf 4094124085)) (node (lf 1080992018976014504) (lf 1153029268558086192) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539327)) (node (node (lf 10773348921001831055364) (lf 1144026468021420090) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512069) (lf 140750240186380) (lf 13490512069) (lf 13490512069)) (node (lf 9445818464107210014928) (lf 1153040265822011472) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 1080963973643681799))) (node (node (node (lf 319495) (lf 139653010219134) (lf 319495) (lf 319495)) (node (lf 26941189316623) (lf 1144039658134208590) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976631447) (lf 882809990501924884) (lf 122609976631447) (lf 122609976631447)) (lf 3178761)) (node (node (lf 5436219409) (lf 14630715438) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 124809469083662) (lf 101717107957911) (lf 101717107957911)) (node (lf 57731139018789) (lf 8560027928508030550048) (lf 57731139018789) (lf 57731139018789)) (lf 3227993)) (node (node (lf 14564139161) (lf 1080962874669400116) (lf 14564139161) (lf 14564139161)) (node (lf 175925887434800) (lf 140752723607612) (lf 175925887434800) (lf 175925887434800)) (node (lf 2056431) (lf 140750240546872) (lf 2056431) (lf 2056431)) (lf 14630821934)) (node (node (lf 88859811084653856798556166) (lf 1035947773545726010) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 855766402102116366) (lf 14698504331) (lf 14698504331)) (lf 2023651) (lf 1035930177937129530))) (node (node (node (lf 1253509) (lf 131950456012912) (lf 1253509) (lf 1253509)) (node (lf 131953274978448) (lf 1080981566367072342) (lf 131953274978448) (lf 131953274978448)) (node (lf 12691900403601495359512) (lf 855771900197208086) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3162391)) (node (node (lf 10134659219) (lf 819754093462863924) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 140752723296278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108203214782563847118798918) (lf 7969876233336327274528) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375473)) (node (node (lf 12684845197) (lf 1026920777310126134) (lf 12684845197) (lf 12684845197)) (node (lf 112713432342723) (lf 140750776721478) (lf 112713432342723) (lf 112713432342723)) (node (lf 1941733) (lf 1153029269363392572) (lf 1941733) (lf 1941733)) (lf 837768495663366196)) (node (node (lf 3288670245) (lf 9372026955618059157562) (lf 3288670245) (lf 3288670245)) (node (lf 12322920481182758518798) (lf 1153009475066789902) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 8523800663) (lf 131955086631024))) (node (node (node (lf 10403029131) (lf 102259816349742) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 1144046261378203760) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 140750240268310) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457327)) (node (node (lf 5838675991) (lf 112162266267700) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 1022424878559035428) (lf 1531963) (lf 1531963)) (node (lf 66528037642343) (lf 1153040262869221412) (lf 66528037642343) (lf 66528037642343)) (lf 3473785)) (node (node (lf 157232310435854) (lf 8855464076158700388406) (lf 157232310435854) (lf 157232310435854)) (node (lf 963880284776317062) (lf 999877191997177868) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1974385) (lf 17181687998) (lf 1974385) (lf 1974385)) (lf 98964099989511)) (node (node (lf 1400875) (lf 15034171596) (lf 1400875) (lf 1400875)) (node (lf 1080987069898621072) (lf 140750240202766) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2089211) (lf 139647037456462))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1026938369496236039) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 139652608131198) (lf 1400995) (lf 1400995)) (node (lf 14430134467) (lf 1153030365788028942) (lf 14430134467) (lf 14430134467)) (lf 2089087)) (node (node (lf 11476885643) (lf 1080966172666970158) (lf 11476885643) (lf 11476885643)) (node (lf 11363464596172608782372) (lf 1144040764222718054) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 123160269373654) (lf 1153030366324899862) (lf 123160269373654) (lf 123160269373654)) (lf 3359031)) (node (node (lf 118209782161559) (lf 112162266611764) (lf 118209782161559) (lf 118209782161559)) (node (lf 105016045559963) (lf 1022420480646676518) (lf 105016045559963) (lf 105016045559963)) (node (lf 66528037642281) (lf 1153022670817132582) (lf 66528037642281) (lf 66528037642281)) (lf 3391869)) (node (node (lf 123156108083344) (lf 1080963974181027894) (lf 123156108083344) (lf 123156108083344)) (node (lf 1646665) (lf 999881590043754508) (lf 1646665) (lf 1646665)) (node (lf 132507192074449) (lf 1153040265016705092) (lf 132507192074449) (lf 132507192074449)) (lf 112162400935990))) (node (node (node (lf 106501) (lf 131956026171504) (lf 106501) (lf 106501)) (node (lf 15906250893) (lf 123159664312398) (lf 15906250893) (lf 15906250893)) (node (lf 65426780905495) (lf 7969714097152671875092) (lf 65426780905495) (lf 65426780905495)) (lf 9445881521099197104318)) (node (node (lf 9597698182) (lf 8053702702) (lf 9597698182) (lf 9597698182)) (node (lf 9002857885867424759956) (lf 1022424876948422668) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1013431976446263456) (lf 1153024869035114522) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522881)) (node (node (lf 5972959257) (lf 1026943872423198772) (lf 5972959257) (lf 5972959257)) (node (lf 1548469) (lf 124807321944120) (lf 1548469) (lf 1548469)) (node (lf 909411) (lf 140752387964976) (lf 909411) (lf 909411)) (lf 98965106622510)) (node (node (lf 12148056227) (lf 1080966172667134010) (lf 12148056227) (lf 12148056227)) (node (lf 14564270277) (lf 8560226075896518934540) (lf 14564270277) (lf 14564270277)) (node (lf 9445818463007429755056) (lf 140753059430504) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 1144014369970962486))) (node (node (node (lf 1630343) (lf 125353252028516) (lf 1630343) (lf 1630343)) (node (lf 11142328842871013457934) (lf 1035947775424774230) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 9076798002144061571270) (lf 999907978860085268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326217)) (node (node (lf 10805715085) (lf 1035953265466703918) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 1022418280415428628) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705812644037) (lf 6936804522011184791584) (lf 134705812644037) (lf 134705812644037)) (lf 3424613)) (node (node (lf 12550627467) (lf 8412553067204515938358) (lf 12550627467) (lf 12550627467)) (node (lf 5033730115) (lf 17181925566) (lf 5033730115) (lf 5033730115)) (node (lf 2056395) (lf 1153030368606601272) (lf 2056395) (lf 2056395)) (lf 125353386082350)) (node (node (lf 127005875298467) (lf 1035951072080609338) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062963875027697860) (lf 1153003977508569102) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1859763) (lf 13691314254))) (node (node (node (lf 1646737) (lf 119858847449134) (lf 1646737) (lf 1646737)) (node (lf 3959840803) (lf 131956429504624) (lf 3959840803) (lf 3959840803)) (node (lf 123159866687640) (lf 1153012774138593302) (lf 123159866687640) (lf 123159866687640)) (lf 3490079)) (node (node (lf 14161207443) (lf 8855256909476329340980) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 1022418281220735008) (lf 8120639541) (lf 8120639541)) (node (lf 128108608413863) (lf 999913477223612448) (lf 128108608413863) (lf 128108608413863)) (lf 3539313)) (node (node (lf 846764701211852940) (lf 8855401025763917086774) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8412634141899923931268) (lf 124809469689944) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584211023) (lf 1044957171957956668) (lf 7584211023) (lf 7584211023)) (lf 119858848112692)) (node (node (lf 7046897705) (lf 126457528238158) (lf 7046897705) (lf 7046897705)) (node (lf 12396716465226540187664) (lf 999895883829346318) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17114783975) (lf 139651668041854)))) (node (node (node (node (lf 1597573) (lf 117656804851798) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 139653010784382) (lf 12550758539) (lf 12550758539)) (node (lf 981902380672499858) (lf 1153040261392826382) (lf 981902380672499858) (lf 981902380672499858)) (lf 25636626542)) (node (node (lf 1206973497100812292) (lf 117661435084846) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101716973740197) (lf 1035953266674679908) (lf 101716973740197) (lf 101716973740197)) (node (lf 139652943790294) (lf 999917874599100438) (lf 139652943790294) (lf 139652943790294)) (lf 3522871)) (node (node (lf 7896026202252887867526) (lf 1080962874132250676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029082) (lf 1022435873809694758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 132506789388489) (lf 1153035864956862502) (lf 132506789388489) (lf 132506789388489)) (lf 3539325)) (node (node (lf 11476967587) (lf 963882482926272570) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 7674593209172499939340) (lf 7047028807) (lf 7047028807)) (node (lf 132507057856721) (lf 1153035867104346182) (lf 132507057856721) (lf 132507057856721)) (lf 119858982330422))) (node (node (node (lf 1155205) (lf 139652607565950) (lf 1155205) (lf 1155205)) (node (lf 15906349197) (lf 126458467762254) (lf 15906349197) (lf 15906349197)) (node (lf 122610110882003) (lf 855785094202720276) (lf 122610110882003) (lf 122610110882003)) (lf 17249059040)) (node (node (lf 3288473615) (lf 1026938369496236078) (lf 3288473615) (lf 3288473615)) (node (lf 1499191) (lf 1022408384407977998) (lf 1499191) (lf 1499191)) (node (lf 827491) (lf 7969876230037792391194) (lf 827491) (lf 827491)) (lf 3211601)) (node (node (lf 12416393367) (lf 1144037462735044660) (lf 12416393367) (lf 12416393367)) (node (lf 139650796044470) (lf 1044959920468590648) (lf 139650796044470) (lf 139650796044470)) (node (lf 13355938164704931299370) (lf 7969840217733447778360) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 13690585093)) (node (node (lf 15369314469) (lf 1008923976758116410) (lf 15369314469) (lf 15369314469)) (node (lf 15638143177) (lf 140752387670028) (lf 15638143177) (lf 15638143177)) (lf 811059) (lf 963872583899070522))) (node (node (node (lf 79791760605869320014184452) (lf 1144039658738401380) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288719377) (lf 1035951073959657558) (lf 3288719377) (lf 3288719377)) (node (lf 9076798002144061472918) (lf 140752387735572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293453)) (node (node (lf 14027071633) (lf 1080990361923141678) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322647) (lf 124809469132820) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003074085041039229124) (lf 999902482107170848) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424615)) (node (node (lf 120409073868939) (lf 9371783759039157452854) (lf 120409073868939) (lf 120409073868939)) (node (lf 13624729795) (lf 124809469526084) (lf 13624729795) (lf 13624729795)) (node (lf 7584194661) (lf 1153040264211398712) (lf 7584194661) (lf 7584194661)) (lf 131950321729582)) (node (node (lf 1035927981128999046) (lf 8486529196882861523002) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1062962225558880396) (lf 999883789201260558) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16443539636) (lf 15034056837))) (node (node (node (lf 7379454317793767374980) (lf 837769590141796398) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 1080989269525135460) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066907) (lf 855785094336938006) (lf 122610245066907) (lf 122610245066907)) (lf 3260709)) (node (node (lf 1220629) (lf 7896044232040197341236) (lf 1220629) (lf 1220629)) (node (lf 101717107974313) (lf 1022431475360464928) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076870068535266394278) (lf 1044957170078908448) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473779)) (node (node (lf 103364428988556) (lf 1035947773277290550) (lf 103364428988556) (lf 103364428988556)) (node (lf 1630279) (lf 127558584352872) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 122058945577028) (lf 7449927727) (lf 7449927727)) (lf 1026919680013271092)) (node (node (lf 15637749927) (lf 119861130395734) (lf 15637749927) (lf 15637749927)) (node (lf 132505178579145) (lf 999900281875922958) (lf 132505178579145) (lf 132505178579145)) (lf 16577781943) (lf 15033491534)))) (node (node (node (node (lf 1597575) (lf 15034171527) (lf 1597575) (lf 1597575)) (node (lf 12684976293) (lf 1144039663368912996) (lf 12684976293) (lf 12684976293)) (node (lf 729157) (lf 5682272796012252938260) (lf 729157) (lf 729157)) (lf 141304358887647)) (node (node (lf 13758472331) (lf 126457528238126) (lf 13758472331) (lf 13758472331)) (node (lf 134702859493557) (lf 1144039658134372452) (lf 134702859493557) (lf 134702859493557)) (node (lf 141302345490641) (lf 1153049058022850582) (lf 141302345490641) (lf 141302345490641)) (lf 3440955)) (node (node (lf 1677910037) (lf 8855401024664405458996) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 1022424879364341808) (lf 1548349) (lf 1548349)) (node (lf 8855486620552901755048) (lf 1153024870511509552) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3441023)) (node (node (lf 8338730055520019054755) (lf 1035940076964331578) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 999900281741705228) (lf 5973352521) (lf 5973352521)) (node (lf 141303419314353) (lf 1153049061244076102) (lf 141303419314353) (lf 141303419314353)) (lf 1035927978913873974))) (node (node (node (lf 1105927) (lf 15033475192) (lf 1105927) (lf 1105927)) (node (lf 1062952877965000844) (lf 131956428636238) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 122610110881943) (lf 7231970434992514236436) (lf 122610110881943) (lf 122610110881943)) (lf 3416479)) (node (node (lf 5435957261) (lf 125358956118062) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245968597014) (lf 1022425976594284558) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1859779) (lf 140752387784730) (lf 1859779) (lf 1859779)) (lf 3391829)) (node (node (lf 14563877013) (lf 8855473082258443518004) (lf 14563877013) (lf 14563877013)) (node (lf 4094107681) (lf 1022424880169648188) (lf 4094107681) (lf 4094107681)) (node (lf 1941707) (lf 972881985465417784) (lf 1941707) (lf 1941707)) (lf 117656670355502)) (node (node (lf 1368103) (lf 9371909862027747311674) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 7969660050658608447502) (lf 14698520779) (lf 14698520779)) (lf 2007267) (lf 1026922978548154426))) (node (node (node (lf 1384583) (lf 1144040758115811430) (lf 1384583) (lf 1384583)) (node (lf 11216124826914795094032) (lf 1026938370838528086) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8120901719) (lf 7305604289999667413014) (lf 8120901719) (lf 8120901719)) (lf 3227925)) (node (node (lf 1543675923) (lf 139646433427502) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1022424877619511318) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003074083391570215076) (lf 140750240350240) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391851)) (node (node (lf 12684894363) (lf 1080976072969682998) (lf 12684894363) (lf 12684894363)) (node (lf 1613893) (lf 1022435875957178438) (lf 1613893) (lf 1613893)) (node (lf 16175177933) (lf 122058542907452) (lf 16175177933) (lf 16175177933)) (lf 139647037456430)) (node (node (lf 3288670247) (lf 8855473085556978401338) (lf 3288670247) (lf 3288670247)) (node (lf 44535523106831) (lf 7305631307199385174030) (lf 44535523106831) (lf 44535523106831)) (lf 8121147479) (lf 126457528238085))) (node (node (node (lf 1812062219) (lf 1035927976698888238) (lf 1812062219) (lf 1812062219)) (node (lf 12282388627) (lf 126458467909734) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331868826) (lf 1153024868766679062) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309863)) (node (node (lf 12147957909) (lf 8855274923874838855732) (lf 12147957909) (lf 12147957909)) (node (lf 833265998702641304) (lf 1044959918857977888) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1908841) (lf 1153018272636338212) (lf 1908841) (lf 1908841)) (lf 3408249)) (node (node (lf 2214780943) (lf 123157517107254) (lf 2214780943) (lf 2214780943)) (node (lf 47834057990211) (lf 6493893502061884063756) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175194343) (lf 140751448555600) (lf 16175194343) (lf 16175194343)) (lf 1080962875541815348)) (node (node (lf 12416589993) (lf 1080981572004216918) (lf 12416589993) (lf 12416589993)) (node (lf 132506252353681) (lf 891817189354029070) (lf 132506252353681) (lf 132506252353681)) (lf 1693419988264484920) (lf 131950455947342)))) (node (node (node (node (lf 1335443) (lf 126458468016230) (lf 1335443) (lf 1335443)) (node (lf 11879620749) (lf 131955086524528) (lf 11879620749) (lf 11879620749)) (node (lf 1531272257321074708) (lf 5903651739295679725588) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 140203773386943)) (node (node (lf 5301985295) (lf 14630371374) (lf 5301985295) (lf 5301985295)) (node (lf 103915996881045) (lf 1144046255204139120) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622460577) (lf 999887088541499418) (lf 123709622460577) (lf 123709622460577)) (lf 3350935)) (node (node (lf 2214797333) (lf 1035947773143072820) (lf 2214797333) (lf 2214797333)) (node (lf 499765) (lf 140752723509296) (lf 499765) (lf 499765)) (node (lf 909421) (lf 1153030368069730352) (lf 909421) (lf 909421)) (lf 100064618266629)) (node (node (lf 88255274414891845003001860) (lf 119859250315322) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 7674737324360576057356) (lf 14027399367) (lf 14027399367)) (node (lf 9445818464107210014896) (lf 140752388227152) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 1080963975187660854))) (node (node (node (lf 581639) (lf 1035953265466703877) (lf 581639) (lf 581639)) (node (lf 25841409253391) (lf 131949449314382) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 972881983049498644) (lf 118211661586583) (lf 118211661586583)) (lf 3211529)) (node (node (lf 9731956877) (lf 139652607492142) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091751) (lf 1044959917650018318) (lf 105015777091751) (lf 105015777091751)) (node (lf 13134568226422340206660) (lf 8560036935707285307424) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3318163)) (node (node (lf 7969822190145161576596) (lf 9372026952319524274228) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175925887434784) (lf 140754334220348) (lf 175925887434784) (lf 175925887434784)) (node (lf 1958091) (lf 7969876246530466807864) (lf 1958091) (lf 1958091)) (lf 14630109191)) (node (node (lf 88859811120682653817520134) (lf 1080983769819512890) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981896882577490058) (lf 7231799294908138962958) (lf 981896882577490058) (lf 981896882577490058)) (lf 2023635) (lf 1080966174076698682))) (node (node (node (lf 1384581) (lf 139646903238776) (lf 1384581) (lf 1384581)) (node (lf 1466419) (lf 9372026971011221946454) (lf 1466419) (lf 1466419)) (node (lf 123709622509769) (lf 7231844335302459260950) (lf 123709622509769) (lf 123709622509769)) (lf 3211543)) (node (node (lf 10403094675) (lf 7896026217641687826484) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 1022424877887946778) (lf 1515577) (lf 1515577)) (node (lf 108203214782563847118798886) (lf 999906880153747488) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408241)) (node (node (lf 10805747853) (lf 1080963973643878454) (lf 10805747853) (lf 10805747853)) (node (lf 125907571876035) (lf 140752723689542) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941709) (lf 1153030368875036732) (lf 1941709) (lf 1941709)) (lf 837768495797583924)) (node (node (lf 3825541157) (lf 1144016568390189114) (lf 3825541157) (lf 3825541157)) (node (lf 12322920480632667160590) (lf 1153011674090078222) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8523800631) (lf 131955086647408))) (node (node (node (lf 13624254603) (lf 963872580610506798) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286629) (lf 139652607492216) (lf 33538930286629) (lf 33538930286629)) (node (lf 123710025195735) (lf 7969876227838769135638) (lf 123710025195735) (lf 123710025195735)) (lf 3309873)) (node (node (lf 5838659603) (lf 963882482523619380) (lf 5838659603) (lf 5838659603)) (node (lf 1414163272303001642) (lf 1022435873675477028) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 62129454243913) (lf 1153018272770555942) (lf 62129454243913) (lf 62129454243913)) (lf 3539321)) (node (node (lf 157231907782670) (lf 9371972910223507357750) (lf 157231907782670) (lf 157231907782670)) (node (lf 1035937878814244998) (lf 1152999579327774732) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454063665) (lf 140753059168360) (lf 62129454063665) (lf 62129454063665)) (lf 98965107179572)) (node (node (lf 3154468899) (lf 125358956970084) (lf 3154468899) (lf 3154468899)) (node (lf 8855446076609772716176) (lf 7969876223440722624526) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2056411) (lf 119861129814102))))))
set_option maxRecDepth 524288 in
private def p26120 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd41b4436d806a0db2186c60106190c3e300830e8623180418843138c020c4a269c4b309a5135e25984d69cd301047654e3f8bfe39a231ac0451c7d001e31a80069dbf12542324e8987163a2276ec17517d102860508083010a152a76bc4691dad3b6e60a817519713b6627e82e51aa53b5e6948d250be6345276ac381096e0d442e5420f8a8a083c10685cb1da7101c20480249da33344699833b1a2d3b3e0108019077d3b361a983bf0032103a2b5c56b09bd3b2e0628ec69d930d3c1bf4ec7810a028a762c04708913b0e6a88ec1867633c275fc209064a055411b4ebd87420e9c1aa4d7598922ee41eb8c4699372fec6ba83d71ae1317e021804505b92f565ea8c5f02f2326a67ac4b10ade178c67a460b8402182a67ac1b909bd182e2b9860a95f7154c3024ac9805e00d41f883d08da700c40198ac915f60a0c59246a9813e0922347c26105c212bc2b785e3037233d415984f70d1e137c35486d29d77080470c4eb9840236f275bc2130a9509160db824d0489384e1948d048c171814709860a8d5b1b943564eb58e1e18e419e4eb384c60a1a368c6d11d613a8e01780331d453ac613082e105653abe2a085a29d5b0e5c74e4dd19ba216ca33dc7130cf53a7674e804e9d57013c74e80929d4708247514d058af2188a681c541046933d6019803519ea341425e8d029d5315dc2774ea79b9a1a82752c27305a93a8e19282388d931b943644ea18ad61372320c6f30c82013a744c3e91d12013a745c04f1d16066a74fc553095e0aa41538199062e13043028e938d8e1bec385465d8e021972381c1391d251bae38486eb0b65195638186549d3b192431f4e9b87ee01ba345c6fb0d151bb637d86ed0b651af637986bc9d331abc324c7030c913a5e19882d49d2b04ec749c0cd00dd3a46067806e9d1f026411b4e8d809e0674745c66b0c7d3a2632086f30d613a1e12d806e8cdb1bcc3364e85909a213c0374db19b620cf2741c13d00dd3a06202835106f939fe16e82d501c604bc0864e6b8bfe11e423b853f1cd539f6734847b0a961034205820b1cf7081c0124e79819e061c03583fc9b6b0c946da4e7784f609e471c4e758bfa179c2bd86228573179415c4e73819a061a35cc6fb0d7139c6068806e8d3b1aa434e471186361812368c68d0d271b94368460b8e221a4c3058e6f8b5a0bfa31dc63b0d2539b66e687049cd716fc3144e698a86171423d42b982020ae2733c37909b9399606180a29cc707dc17d4e3d875201ba6d6c6011b560c4c6d6827904f638f2321c643009d36ae3008549041a083c6d54e6183ea146a273c4e70a311b662ab859c8a5f1b642974e5f8af2188272ec1011929396672c83b7120d18ee31d87050c09396e2f486209cb3180423c4e5786f2365272ac5dd0c1938ee30085c904f209ec71d847c9ca710646bc47078c02052c23c84770a92172418a46378c6e1c1a728c55907e20f326e5c55f1b95393e10483251b97027411b414f8c02053c1de8dcb0c02083c0a783129c9b15c43074e4b8af2189a724c09f17f5391e2ef860c88cf038c089446388c601ac233444f9c2619ea224c44f0b7e1122722c5731bb1390e2ed856b0c15138625884e09c8307bc0f484d09c7f12d425c81ca8dab14bc38287130da938f61de8e3b8776009271cc3b9076a009271bc5cb1c6b02241a980eb004938ce2af83251c3538c627c84de8d9f1b3c38b4e2f896e12e40124e2d8bba1822715c7070e121b7a714c55f1979389e2b286089c4b12cc2ae8cbc9c47027411a4e219c261c42367c6fb0d9d387e100824485eb0bd42974e1d8da21b9435d4e0f81920972308c6111c1e091270dc09d0471386613282fe9c2f04c40854e15880610a229ec53f0a7a11d2709c7130e0919f6372867c9c23080412586111c1f19f437287189c1b029c052801900c60432705c0dd01f1072602281c88c871b6c3214e0984ee172c07382d69c0f0d241bf44e5808a13940e542ad806607a40c681b485470a8c2dd82ac9c0b01140f581c89c07101423b4e0184da0c326ffc10b0be204326fec26b05ad37ee1cf83fa9bf317042e484469bef126c24c85a29beb10bc21a85ca9be703ac237840e9be300c409a806e9bdf139c1d18de689d312d4274854a9bdb011c6f64ce189220fe266dc1eb03d208ca66cccd907160e2466d4cd999c20e4466c4ded869e0df26f5cda9070632fe1ce839f078d32f630082090a9532ee65d8cbf03aa32f265dc1db03c232ea6f3c0451bcd37a61db854a9bcf073401183809bcb011c1d1806e99e733cc2bf8ce89bc7054c0ab82aa9bc3057c0b182aa8cd71c0c3354ddd83d237726efc139030d3776022818d0399376e1f6806e9bb3177c3084dd7875a01ba6eac7050c761a4c37482ff0a5616ca6e9c5210a4a16cc17f8dd18dda1bec34b4dcf80c611926e6c7130d25372e2e4847c9b930c6c6b444cf8966133a6e3c5f10b951a9e2ff83b708f518e631c86a69b7f0d8401246959b7e18ec3828dbb0d2a18dc6e2c7150c1e147c3024dc38e2a370638486949b7f1a4c38883010b5a18326dec26305fd36ee1818db98a4a18126dbc51f0c1136d610483108daf09cc19942f58e121b5a179c2f500d20bca6d9c2e70bf136c63508daf8e261c426d6c47b0b920c4a6d5c47b081610340124da9869e0e1228ac5eb0c51144e289806d0a29) (q (ReplayFast.packedGroup 6 0x2dc1f58e99011d3d9e071810c9ecb0824192830c9ec717ac1948622862b150418a4dbb863636ea146c19905193d8613985ca8c2315cc3084f5f875e14727aec31d1d713d6e2b9860e9eb317543764f578b9a172a7aac0b301253d4e0d982aa9ea30c8c7004f3d86463cf27a7c3250412157c65e85c706253d360f8825c9e970b942fc4eeb8b9a3baa710ce210c193d2610783129e8f04047a2c45708553d0e080837908593d06095810a9e7f06cc2684f3d84da0c3a79dc6bf0bf13ce604f8575048d3cde32387049e6b09347274f338a9208da798c26506013cbe09881109e5b16d42dd86230a820c3271bc6190c2a38dc65e4f27827611b403381869e4704e417c4ef183661b8a1ffc06307fd323e13682a692af0c9477840fd92e23c9c79180fd130e255c1db879d08f21014233814912ce115c78d83f3014612747968c8f02ee3032796c4a3093a33aa115c22b0a953cae096810a9c37100c70d4f298366157426b4f278c6603f2792c14b1b593c8e07e897112ea125c4ab8f1b876e080a78bc14b0d4d3906104830c930309b42e5495f8abe02741e8494b8106029a3cdc2091c0103f63cd80fd12e216e43ce89568f37261c4b8898101fa257c1bb89890ba615c430487170e2a1ae435f89570f3a10144b3879b1e3521e61978d7c8f3b0edc23a4799869a0d921bbc5e70af618821b8c32f1af5080e2af809d079907fe27b836f09d903f64c0895f12e23c5c4c4894b12ea11fc4b38e2d0e36199c38b86bf0d721c6433e85dd0b7216d42b887990f3a100c4c384570bea17e4214842b09ee079c1b7837706e213b4279853f036e11ec43c8141013e092c0bd824903fe080c05c80fc929725c44ba895f1e2e26242b889870ba6182438a86370e2e1afc35c89811c82252a790c09f17f93c6e31b894b92fa154c4a54e41930e11fc4b3879b88ae100c2fa842909ee0dbc72085bf12ae1e7c3cd83b70ab611ec26784d106c205240a281a90049390627684f30a62390478d81c89297252c3024f1f9c42181278ec7051b5e183a78dc18d09a13c5e78b89709e330d241be4f17890225d278ac17308553c4e3028e6d06013c4604f8bf09e1f15ec2f383a11e1b0ebc2764f0b8af6179c27a84ed03de1472784c18509593c1e0b98c7c9e0b33a467283d717b93c0e0f781c89d43038c6ff498193023a8270dc457085126064ba8e1b12ce257c4c3898106f2178422b8403085225c435c84810e2e38b44c44e1b9c3625d2780c7010bea3bfe36086f49dfb098c30486eb0e293bee16f82a49df318dc37b4ef7813e3012750c95f10f23a8404f8063014a304a77ac4fb0bed252e18b831f0636239c4a5814b1de709b4778c20906253bbe19183129ddb02040534ec39d86349a775c1b305493ba663e84251af53b9e081865d0c793b960408e649dc70204051430584c60c12755c0c501493a8643c895f013e304c05280a7018200640408cf1021632de65b8173192939fe0fc85169cfb00840854e6781c6042a70dc47f12e1102622484470812042a709c47f1c23101423a4e0d83f2146a6c9c0c30149344668884db1b2537ce1a4838081ff08fc29740fd81fa03fc003863c9bd7115c2fa4ce1804e3aaa389c5ff1cf91c260f982f681430104050470398be39fa380c5e11ccd1bee2b98e108df3011c6f5456b896215aa379c5fd1c251bc62588ea08ddf07dc38146e580863832371c55f1c351b6e1d58ce08d9710bc6f944bf895e12fa078c02901e1137625884dc833b00ac0ce419f8056067a0cdc02b03350d6e016835a8123009c048408f804e023a049c0270125040e01d8102837b00f40de41bf807a06fa0ddc03d0375070601e81c089bf12c426f46b78e121ada362c7090d89191e38986468d831c4c36546878e261a1a332c7130cc919be36d866e8c9b1b6c32646b38db61aca355c6f30d55198637986608caf1bcc32b46678d82199a297c6e50a5d1b1e37286e28d7f1bec37c46838df61a0a35ac6fb0d8d1a7e34f86b48cff1afc33f46778d7e19da338c6bf0ce1001e38080068ce71c0433945b38de216ca374c6ef0b65191e37485b2809f191c02746458c8a013a31fc63f009d18f631e804e9dc306642614e318ac612c471844c1895e1302261c4af09853b260238ec89d8f01047634ebd896e3af270bc0431c2d34162fe8d049ccb01047324ea9896a3aa2727c55f1c9d2b262ab8ac89d03011c7404db58c0236d2725c5fd1c95397e2fe8e5e9cb717f472d4dff808637fa272c1eb09c93b2e0f481c89c8312cc7204e0b8062382a703c0471c0d119e02184669c5b15c47164e038bfe380a700c6011c0137be0f78dee839701140e541cd808a07320e8c04503a10e060238380870b011c1c2437f808e0dfa1bec04706f90e0e02383829b53011c6d446258bfa1892311c5fd0c45189e2fe86268c4317f431046298bfa18a228ac5fd0a29073e02281ce88f317fc23c44778bfe11da18ac601062911f62ff847c88eb17fc23a447b8bfe11ea0cbc4b9032d0d5625b8354814f010405344f5896a13d2086c0430219043e021810e8227010c089411180860442052c0410149028e02080a281f300c407c410b8086042a268c4b309a1135625984d489e712d427944f1896a13c2277c4b509dd13b625a84ec836b00cc0da4367806a0d9a1b2c03506c90dae01a836a86d3) (ReplayFast.packedGroup 6 0x1954001502f853221226f3c57f1bcd40b6035806d05f524de49984fb126d40ae17288e2a05312cc25a81fb0a3201ac17d4849896612e442446819b9a1a027ebc12f1f5f16f42e284b5096e0dfc2264f8b96e62db42f98b329e7f12cc25c81f5036938265a9841b16d937ce12d85a29bdf12cc25b83689bcf08f40de46d18bc633d40dc86d0960709640fd859e95a32c0c5688283165d2c7e1d28368963b2cbc19d8b1c8c7b19cc31e484983e606d2403caf916660cec58f477d83d6072a275c3ad0b32139e06883fc887f05240a2802485a31594165c5d30c110b162e68f3e81cb00ec0728bc6821f157426740e5807a2f8c01f8c0701ca043c1628bf105a217341658c0f09ce0e8c1ce8c15087e300a273c5cd007a2f8c01f8c07088a300c2738c15087f13ac5ef841b05422eea168c03f180e0b441658c0e85a3382c5dd803f180e106c601839d1c162eec072803f180e0d2421f8444821f039401f8c07021e10e460782d10efa2eec4038c03069211142e6843f898e10fc60a48078efa2eec01f8c07021e10e420d8c0e8efb0b4401f8c07021e10e460780e5007a2f8c70582a1053a17345ef8bf1088a300c2758c1509cf07bc27344eb8be612f4424444586920da2168c03f180e043c21c8c0f073a105c601410f807e301c1688c0f088a01ac1ce810f1806037420d8bba888b0b44607803f180e00f45f18def182a044c072802101ba2eec21f85cd06d2106c601443f81ca00f45f18fd717e217cc3be841b0506300c5ef84cd06d10b4601f8c0702620652072c03f180e0394165c131087206561d0846881cb06545ee812d007a2f8c01f8c0715862b0416580e509d63f6c08540e5807a2f8c01f8c0715862b047958021003e03940e6843f00da0e02165c19517ba04b401e8be3007e301c5618ac1059a0b4416582c51c1210fc0864195807a2f8c01f8c0715862b040ca843f100e11141668bfc888b00fc6038ac1032a2b0c01e8be309d63f6c089843f887e11142e54195807a2f8c6f382cb032a37cc7c58bf09be70cec7028be89bcf07ac0f68be906762fc2403cc0f007a2f8c01f8c0715862b046f98c031bce37746f78bdf09aa305425e880708ae21226f3cde7059a0b441628e090219379e03580690702379c1a882d11f5d382e0958e0a9e0713d478184eca04f135c0fa84cea04b156c1b084d6a047157c11c40c9819203441e5435d8aae0fbc1ae83ca8b27164c2c6854aa0430edc23c4e3b8b9238ea79dce4705ca3cec38b501f8652145277dc55309f63bea2d3cf1f0c1116962d385310b4940762ab83f10b391c06258870083c304b4086419d83c2067280dc39f07053c062b384b109fa3c0280cc70d0d8e160271dc47d077a38ea80bc405088d405631b86049b5b11bc6d650138aba08da808c5030be93d863008f60a01f11fc701500d88fe1e72805c5f51dfe1372804c6090a520bfa209c6830d7e1bb414484130bf1401e2fb90058d7e1b82759c2e71d65400e139830ca00314242bb859c9fff15e472d4ffd9efa18227fdc4810c413fe61d4836c8c8f09843234ea79d4e0cf27fbc5fd0bd63fd613585ca9fe717bc2e5409b8136097277dc7190e2e1b2435f84c10bee066477d4ff18b820a927f0cfe10e311b1636286de9f333e6438b4fef8a0613047f585f69fdb140c25f4feb8d8a1bda7f4c13b1fcf033c0c34fe584e203d41534fe3847608dc0d3820b00493f8636385829de308247784fdf863a18127eec7310e663c944484ee186ae3b8279fc55d1e7d3f6e07380e50b950f46298853f07950f261e88537079109e613c820d06253f662ae84d09faf04bc0f682c505ed3f5601380b70c793f4e29c85490799161e2c785870a953f4614c80f8898b0ea42ab84c49f9f155428c45058b9a135a27fc57b0c5106f6322867f04ad067601e802b031613fc0de86730cd218f4282819c9f933f2428d4fcd80da3dfa7e5cd111b493f2603484649edb01a47b64fc783ce33827e2c13b030d3f0e298853f07993f0609d846a9f7f3734350833e9d1b15fc6d344ff805613fc27c8e8c9f7b01b403283fc9f770e3c3204fb981a20ff47dbc06d04b93ed62a8831f0c093ece15781011eea324216dc5370a9208ca169c2db0b820b4a7d8c12301ae109408146e9802e01ba338c6930dd1131626283668cc31984081465b81d2172a163c0c5014501360c881b4809713240da404980960124026819b0ce2196c327800381e2000c04742bd858e0af42e54faf8596172a7d6c6710c9d3eae26583689f5306fc33986689f4f131c1b440bf80f602fc0514fa58b8e16f416c45a98b5216bc7d1c6091b860bfa7d0c20912ae0c941368279046e08e47cfc1f103693e7613082e1050d38f601a8e3c9f37101422546b78d6e1bda7ccc6bf0bed37466e88eb89f2f3a4c25f4295826a0a5417d4f9583ae07027c9c13505552c3e5ab8b0f09b62da27c8c2c102213e3e032806305f53e361608f8b825e0be27c4ced308953e1e2ed8e430d9e1bc27c2c5c10b92112a7c1c201048d3e0603d80a29eff01ac17c4df3873a37ca7bec6bf0e2d3dee0c5819a9ef300d401783ca9eef08241884f75825a04427b9c0c101493dc607886550cbd3dbe2b9860897a705e45e94f4788063d1a18ac27306520c547b1430184c60c641804f6d80c609727b5c5d30c1909260db82489ed3))) (q (q (ReplayFast.packedGroup 6 0x37e66fc8e1708a1409e813851b099d3bfe2ea856309fa137c77f85f6a24b0f241e680351c71448e80290dea24300742074dbf835636fa270c69309c1447e2ac85a2a23b19f434642458aee16841228ea89fe316d47f8511b825e04327f0c2511fc144665f88f91178d020e77680a701060c4a740cdb7200a093a6dbc503216519ce7408ded08f50e4e2a984c0849f140c86f42438ba61a8c35086371b5e36dc30241bf8402130425f85f70bea0ba41758393033619a433586730c7e093c1a080ad1f06090c2b781bea16715a485951178ab20fc404e86e3079a069c71c5115a21e10fc23b8479081a444e1de8024a223071c0cb510f88160eec23a510d876e0274885c55f079d437e2ec90dea213082413686e3034e4422151c03300be00c402e82f9054544261048e4f0dc6157c0f8825d0066014c78f90b6a20f3e4c1524f03804a011c7815105834e065a881c5c50a9544060c084a6a1ff09b44ab4ee187e202747e983c91dc21b8a6edc3f31bb543f687e85c908e943f623c84750b72102c15281a7087d3e667f085d3066a3e6287dc559041208ca87cc21f02e13e662818f9905a13f862b2854f05a2140c7f050f79ec6150485d50f58636080457d8e6d1c3143ce18d86050e0a37342ef8e190a52169a878c5a721df1c1429490daa0070824801417b8ae6027c0bd8608a01b101480650ed86620ccc104814b04e60c4a7cfc55f20463e7c11b5007a00e160a74dc3f51d3543ae7ef8e6d1eb943a613989568d9b12c43664f498c023d22871c54721c537662a88dd88dd300d4374409183aa024282dc1db20b50a7609a829c9e77174c79d420f8c02083a76ac0471da93a9e18c8ea6a04b0c9c81250b38aa242ca7f9c6351fe53f262e985a68b530ebc7e445278a4e16a27a3c5e51e8d3c0e2bd8f029d23010c74850638242418a7abc4b31ead40fe0ea903e960715645814ef186463bc277ac5d51de9439e1d38468a13307d484c50c583ea4312025c1f5009541de09d9076a0df07cc837507f825641fa834c49120d13dee0ea8f7a86bb0ed41ae4fed8a9e3fb2822c53320893f4609a8fd08e0315b438050018aaa40027d3c3a91f4d3e460978f908ad7176c2b546f18bb61bc2365c34d0d951bce2f586f281cb00e40724445873a111227fc5e709fd3ca62e68f28a1cb0e7c7644ecb831a3b2a703c39d1c0d3c0e2f38f02a1c7196c0448150a1c305dc5f74eb5863e094475a8fb4a1770ca4801427184e242ea78fce391cee050c1894dd99e3e376286fc2e50bed437679a833c9e7319f479c4e7b813a12cc1db8713079e152c0a2814906c239ea753cea71eb9436e6e682fea04b17340d986e3204a082c103802504e203d415550d98a3e14947d150d78bde13d286ac09f0aea182438c867d0d5a434e125852d07bd43461d7846c9d0707dc74150cf875611a285cc319217142661d49098a19b00ec08e8640a197011401281c7021543260628ee2a18f07dc7b682f8a18b132c0da46e987e20fdc3748364a18715642d050c18afa0fea785cf0b0a2542fe29885410465375e0fc8dd6a17b0224043854aa17709bc01250b984c63d743408288829b05340124e91825a3a424c0c601130142de4ab8cbd216b051c0a18e2e8187071c27740a181860282859c2510b0542c61cf837ea15f11e423d8405091942b609690ad021a103423a471b8352065a0bdc71b02f542b609690aba0a63d9c23d50a9880a121423a471b8cce1c6a780c5e108ae3c02853c55703f2166471e83c69ca7394c62050a5981a36641eb8d90a14715dc27650a18882043284fc12f0582042a32dc0eb0cb5426e039909aa13b01a40328186a13702ac04742198432152a76fc3a1027610cc76f423b80ea02dc74e9086846308c429c823a9fe7007c0e481cb04ee3fca84cc4cb0a31425e09e82f8a12b04f483c509387520da2848c0c10145423e08781b4a11b04f4845c3af08d10df61d1837c9eaf09ac7ab508986920e741b24465874e1192843c0b7011d42160fd806ea1073f6c086508187420df283fc0dd021941f616182bb0b9541ee2f58624a0f307ec17d50778756127c2354fbb807e3eea83ac00b002601ba839c009002201ba14dc29b051e172a001c649000541c6031806708d90d9e1a583668d9b1bac36684e0a0df0a3c0da506d83f6146214ec0f905220a742e5506b886e419a834c3ab026210dc2324fab87523eaa6f9c5591be5419e0988f66a0cb177c1708db10c113eb61a6836a812302447d68f7aa0c7036414180f0a0c31324156505f826210dc086505d831600f4745505b807a0e3c26d86450cee06fa82cc023003e0da403580f8a0af019c032836920ab008c0da5053887a039c086505181c6385a6e7c0671b9d067e0ea818b033d413e0fd81f309a10fe61fe83f9209b155c1e74f19873a3c626ebc0d11bad2c568268b3495b7109456d4b1396262c5419d8b2496270cdc19c8b12a09b0cdc593504b810238ba822c5452089412602180451f492ae60568ab8a08f36bc3065045847240d411b5043827a0eac2365041896a410450f8a1b89f2286a820c50309f62862076c0ed1c5d40ce8198b5107222d9281fc2851ef540f62cb8512a07700cc0178238a07302cc81bc075011d40d625984b91f3d3e4e1798f9305f140ce1cc8395169540c60c58e8a955302cc05d8aa88007) (ReplayFast.packedGroup 6 0x21ca127c55105ca08248d1870d0d8e0b9c16f820b1a462402105c329041623846db826d06423bac4b6420b90ce21d41948d2281370adc04d8d4109021e7420687ad04164014897420b8aa2443c1db855f0bfa185c12788850af6440c10582070e5a1cac01247ada01a1ebc3d684d09a8322046a0870d0d8e36dc85989bb09ee0b1475a88f09a8315a412887b31f6a30bc6db8503229a1b1269bc207087d30be3d888f1204a26ea127c55104a215a412785848c2f158c27e8581049f0f84101409b8136120424186170c36348c1278c7505e5026e04d819d0dfa1c34385870f0d8e1afc31c91a5185e22e42bd901f10e930be10482511d6a36dc859833d09ee0c5c85d91aa8dfb08242a886051f6a0c5c85d879111c245c4884409b8136186c30b848309020abc69182f3049f124c5938c2f1a6e38a40188457100239dc7b2419d8296408204dc5d901361bf47ee870b0e1e1a0c34586bf0c7244bc12790df0bf213dc22d8d41067a09540ce87d9201a46a419088649fbb15443028fb5062e46a445c88670af6442237ec5510ac613f48d286fd0d8e3cd42c1409b8bb20abc2a88e8104a215a477f91231d6a13dc04d870d0e161c3c36386bf0c7216142fc834307c2114c880409b8412157c3028317207646a47ee84b50af6179c2778e291d96336c8b6809b046546a6104855f0bfa0edc3ce91030b9218641864fdd94da2084812891e856f0adc8d891a910f63f7489785fd04a215a475a898f128623ac2f4915b132a140c36284170bf546c62a891b1090612048d986f70c6e08248d151b3a25e27ba8d8c5510412468c386870b0e1e1b1c35f8639234a46c4438c871065213fc44b51b19b6e082412890b31d6a0cf427b8317217623f48d551af8aba134a8d6c27306523d928d5c8e1058a25b28d1c605062e42ec4a987870f123c9215bc2b7234646a62408990a3470abc7ee91a523450676130819d050d468e4cb832b09fd3f7637e86f70d8e18dc7da899111d6443c8aa89951b6e21ea343c14b201d0ade15b86869a830c5c18f87d911fb052c89f47d990ce0b1445b4687864a3f7215bceb5055e0adc30d849309061204691891305e6115c69b42b7a24613dc77f856904a20adc19285d9055e1f642bd85e709da422434385f908a6105c68d90c71a811a1e37e867d013e092215bd12309ee3ad477f856904a217642a888fd0dfa1bdc37a86ff0cfa18dc34386390c0a0d0c18b87d90af6179c2778249036e05dc15b5123a24642ca3ecca010fb61f6479248fda34623f24e7c0d901e123d64e782c511e9469e35886ab06b509262bd85e7049213ba8d2c4fd0baa17da8d1c24f21be13dc16289e4a34313f4859519f85ce0cf28cec2e71d6913461db855f013a4434101849707e60fb43ce9115221e0da42dc8207035208d426881f904b9466e0d48368a333125c1f6910f06d146162589184a32f0ef41dd8271004a069c1525195813a080c7e983c9046a0ed47d5519384020c0a8c8c327013a3f4c6e5518f82e60ad28c6c5592186125c1fa911506ca06a4269518b880a172a827c3270b9a3ca416281b31ea63bac82783a9046202646f8518984ee00928c3c17506813ace2f784f285131a0c35f8289083217ea6f5c3191d6514161b483c8883f14141ab84d1055213dc077841e8d6f175c6f5441f8d6e107a8c2c5e10dd945c604e8c6f22e1460e27b82c4a20b09bc88251818af6179c2774eb1828206040ba817317de31c405f8e0b02d106762ec90df033a3ac28bfc3a706c945f60d48232a2f70d5c8865179890244528bbd02522b545d6193855f013a1b8c81d816d02de06cc0d384a301ea080c1e483b51c7245ce02c836898df0c9c0c180f7228530c66378c30a2e3157c2a08fc3204640ec0d68ddaa2df09ac0fb82bf04ba016c0299115220b081c882516d8a6e152411c516b864e02740b684a3030a3f4c12e81ad204539ae2408e6aa2d30d348aa513d89661574794913d22a944868908150a2cf00cc0178230a2cb054406f8170a2c706dc2775161890240828a9c50522a613428aec09d1b9645740b6515f864e120423c9115034e0b6a8aec4a31fa5456e79482c51eae0d348a94f458bae3d128acc327013a0edc8868231040606cc8abc3ed06d1455679482c522a70ea41b25151804205428a7c17706853d4e2e68f52a29b105c37086bf0bf537a62ab8de8a297422426946d79b6a1b5c4ab514982b208e28a3c1a70471451620c8ceaa1c30ce45f94d3f81c6427a1a5c34b077d31be20c841d1a7d2fb65f6817718dd31d61398f6497e731d40bb8bf2986743846654c319862105c61950e1a1c231c28a1c09d02e1348e190879a985f30bc24984191a6d346e69184171a353bfe0dc8efea283019403182f8a27f11dc23c85c90a920c4a267c5cd099d30fe20e8c3e9fdf153c7f746c58a9e140c7f686c50b0544f61a5854aa27714c489cc53f078d34be1a5836a9a5b07dc17c4c2d985a107420c8d2d1a5e44de1d383689b7f15a42c144cf8ab6133c6df84d0835706ac012513586960d92187c333061d013e027869f07c944ce51182e7121144c649282e714fd44be2eb84570bf1449e893894105c2262a896c13701f13c3623481951e1944ae098810ca207440c23a512989fa2a42893c2e705ca23a2813d089099e0e8c81346b78d6e17d21a9c353081d)) (q (ReplayFast.packedGroup 6 0x50c1918ac907e2082404e82031de2445c1e483b522e521de1998f649017026c3158a068fbf0b142cb904e8fb30f348ab83ce8f5b0c6c13285e50f37374c6ea86048ef30c9c775474f880646122d7c52b0b5e0bfa1adc4bd06b513fe1368eee89a30e64320417d8666348a04dc09b0c59030e199879a8137026c0be80c310ba216c50f84d114f5030e061861b0936124c2418481117628c4524809f08ae2fe466986e51dda092663c81731951030e06187510e9e22ec268889881871eb406185150a7e13fc2f5831b0bfa1de43828dcd1eba464c0a08e6b04911de618d860515f614843bc82e704c63d7434b86bf082644bc2ea8a751c262962061c2010f5a0c6c30c80c30e0a37347ae919305fe050412f8249221e11dc8b084790b7210343ef87dd120a0ef4012832722be069c8b782a48493280c49083270fb1030e3d685eb063617f43028afb0a9a147c29082490d321a5c33e86bf04021de41738263051244bc20984f70baa21dc88780c3076e40348109103101a202c69b40c38fbe1f7450c80c3222921de53a84ef146206dc438c09f04951de6438910f10ee0edc101910d07e600d426880570ef209748ac48778fbe1f7448291771425092618d8afb1eba464c0a085eb0bfa21c48b084790a920922438c823104e24848bb8a6e8f5b03f4208c31b08221eb46dc441186360b942ec82651c321eb434b86050d7e374c20885f88fb345ac8ae46798aea14ba0bec09b02fa19e239bc8bd0ccb0c6c2a886050e1e18e43828dcd0cca1c3233cc31b0aa2181438786390e0a373438686650ea61d5445e84d11135199633e887284ab403c4fc419d86361eb20bec09b0636154430287050e1a19f46e6870f0c7221cc38586bf02fa120c24088ab225e1adc17384f70a061f620bec09b10e206742f584ff02f906762fe809b10e217ac30c861b06361544302870f0c721c146e6870b0d7e1c3433e887304aa21940ce86650d6e19e4806873709a106762f5866503392196022804709e91d2e2a482348cf312d43988733111e4454202820704ea071c88885cb220a06a42e7419d8e1a19f43828dcd0e1e18e443986c71122157c44f85670b06160412683e1232a4644277819d10cd1996386867d0e0a3734387863910e617ac27b850309de01140e382bf0cca45e401a910d0e6119963ec827d10c9095604d88710bd605f20cec2bf10c905f618d85510c0a1c3433e87051b9a1c3c31c88730e161a2c0ce86650d8e1a4c0be88b90e961d34268889682fb1afc258856309fa17548d2820b09ba160c2c085f505be0ba40db838d04aa0cec20886ed04be099c16c81bb01f619e434f83e507ae05f2439c2510ad2464c8c38f8290e323d404d831b0aa2181438586bf0f5a21c424984830902258c22b912f1aaa0b9c19388e090e30c6c2a886050e1a1b1c3828dcd0f5a21c438586bf09fe21dc29f88731c2221d243bc31b0aa2181438586bf0e1a1b1c3828dcd0f5a21c427f86290bd221ca438c31b232621c40a08e6a90e721dc43984fd0d6d23d604d82fd0655219638786390e0a373443248718aa243ac8598db709ee46aa432c2e706023ac419f47ad8e1e18e43828dcd0e161a2c0cec2e50bb20994798918f067d026e04d819d13b6217442d83251e4a29ea0cec09b033a26fc3df87c109a22662352c2e5225d067604d819d0d4a1bf624086fc8d4b1eb44328d23055e0bcc1728d23064a1a941728921063e2c8c12746a58d4a248418f833c8f5b1eb4432c325200603f23d6c24d1a460abc17282f30f59093e2ec824e8f5b348c1928e4f120a0c7c695419d8c36067437ec32511f9067604d819d1175093e1308412833b0ca407e82e50c3206748638a03064a28c46c99109013e248418f8bea8493241489e8a12833b393c501409b8136067412487c50f8613444cd42499382067612484810e0e0ca4124819d0f421e8c16d419d849212040ce82e1049d10060a590fe849f052c87f8e5884930674124824f0801107e74c83e488030c948018972849f348c17089228493067430c832912e60b841928a052212248a0cec19d09021544127870f0c7209243a9875505b70c94792424984a2092419e424f8c0a092618b88fc833b06748d68972833b0824502819d1a46248c18f8fb50e161a0c124419d8c3222f475a819d124509267ce81991c65067619091088137154404d82df05ce09240ce824f0e1a181418b833505b61ecc617855f013a140c44085691b6e1b1437083570d6a0f3c1c9819922d9093e12782db89021e742e484010b72443c2af83b7221a080c3d6803507da175c22b84d106d21d7c0d9841e849f1b1c47888811b6e42cc8c189ba833b092417282e705be0672105c56309fa175426f419d8aa206743868605062e1bf424091a8833b082c240819c84171b1c1058d2318ea2382124c2e505ce0b7c127855113221204124870d0c0a0c5c3d487ab128623ac88a90fd220a069c0e1916d1c1e0b6a124c87b0d8e19f412885691b6e42cc27b84fd11ea092404f861791da0b144d142b786463c92127c2e505ce0b7c2a8820923461c3438586930d8e1afc1278481056e1c1c30a8619065221c46db90b30c2e13dc27784ed1d9642248d789548c2f23944bd826d06423baa15bc56309fa175426e90b30bea1adc1b78453056e348c43285e9202d0ade30a8329202e) (ReplayFast.packedGroup 6 0x93c2d782fd076e067485482a1221a080c1d2832b07fa4504327467f99da303c0bb8c908c9f118c69e8d7b05ca115c4b242a1849e0edc0ce855f064e02748868203006a0e9473c8fb907fa05c46e5823100a603d42a282a11fc6102c7fb45af833a18ca127c19d0cfe16bc72c82f30c0e3d14598824f1cb20bcc5988e5912d6246c130c5d904c23ed418f84130e15093e72c892b12ea0c7c127870b0c9d16be2d789548cff1c0c33f85af116a25ac4dc8e810e273bc45314703833a299a33fc5af0c0e06747a289b9064643da2d7c5af033a0c6c32788150e09193e302855114cd16be0ce831b14ce28ac38188b50e1a09441008f38882b13dc75443f98d7e1ada109cf91192106762bc819d082a095c23185fd042616bc1fc82f31cb22ccc6a78de908ae200c40289af029636aa1fcc57904ae17f47b183f88b5f084c20a8579033a095c2fe840107f3118c4d788831342115c04f8b6d181e252c6f44257890a396a109c713082a0edc8548463063606742ab85790afa17f41fc840308ae175c5b68d651bd2085c10d8213129633f45d6859f1a4a303c0ee80b5012613dc32786b70cfe1bdc12b85af013e24321fcc3b707f2201448a88ad21d6154c73d8a4c8e2710541db90a908c60c6c0ce85570af20fe43898457064e3592389c31b100a22b4513809f064e1c4c7768bf4890f17ac3114415833a1054231848710160bcc72c8d4f08ae290a243c5eb090e397a20ac80b082a255472c82f3033a26e448d831f064a34ca20ac80b0bd215e420a480b8aae15e4405881710263d644dc480b833a15e418d8557145622d404f85750e061c3433e8f83049a168c1938eab17e91c0e409881715f6409453146eb85ce100c2eb912f0dee16be6e0831904c606fe2d786ea833b15e438183b721520674438814b1e9d067638183b7215206fc2ab85790bfa0c6c1fc819d15f618142928521221a080c78c85951016098c17382ff0d2e104c49385d109d9249e35f8413225e1754527480b8eda39ec493419d8e0606fc1db90a90af21c2c38286b90d7e37348868203033a3c642ca892911c6202c2f584ec92530b9c7ae912f1159202e48a890d1252100c22b85d710151c0e0df870312aa0bcc72c8a35116a26e41928e4f1456364c04f8bea946b0c7c48d4955a35a26e2381c703037e15e42f584158636205438286050a4a147c48d88b51456098c1738eb92172027c34c8697082a19f41448955049613dc8b18a64902b373448d8f5d11691c0e208896a837f06fc40a83b7215221c4381832b0636118c2088965064e115c6aa487188c6220c4d789a10406115c04f8eab1f7e186c5fc4703863609ac2f581bf076e42a423185570af217f41fc88710402358c0a08eed23261a6434b869d0cfa1afc3878afb0c0a147c381861b1ef2115c8978fbf05be1de451a4fbf813e30327bcc80522ee2932381c26b0bd617f428a870308de06dc7ab824b013e28d26b1c557076e0fe42f585792042186c62f871290e3118c456832708ae358c30d8d54902b052c79e861b204120460a583291e7916b620187ac87f3018401a802f00b60fe47bc41bf8ab209f42bc89fd116a204c40b8811102a40947ac8a631372154c87a8201063618144b5870d0e161c1438785eb0d9219f435f8dcd0c720bfc2d68267037e13dc27d8a651d5206dc515857510e137f607d8dfc9eb30c9c1368209216e1b8c0d38f1e9bfb0b7c6fe4f4b88ae202a7a2c2450c653cc632d90bd02a13bbe8b683ce9dd7082485d46478bb2191a767c26b01ee0bc41534eb18af613b26dfc2511b7d3a6618c82e71f7e3d72373c6df0dba1b9c6e0867b0c7221ca73bc2510ad21612735c0350066135a0d5c1ab22a53966173902a9c6717647a546cd86f21b325f6cecf02a11bfe619861b17da3322122c09b048a31d437f809b0c56288a6eac19905151bfe122809b0dfe31d61f88f1a90170de421446ff848a31d4405809b0c561bfa44ec4031e891bfe807831b0ab21bfc16f82e51baa1c3438587050d7e37343f287e7113a44cc4fd89ed12b6080413587790d6e15d42d78a1709f6154c50e852f0aee0ecc3894dd585ca0b7c57d913312b6285c6a0c26b0ef11bfe37f870b0d7e44bc4fd46ff8636181457d87e713f6285c20185d7225e374c37f825f04c618e4484833d049a413a63ac1411016026c3158c7505ca0b7c18d889d2266256c8c9832704d61a74775870f15f6285a63ac14118e934de193886c98eb0914405831b0bfe026c31587e50fce22748c984110d2e1a746e6895b0d7e1c3c350912f15f60cf44fd8a17049a11fc70985f122b6443c29f8909231a098c27b8288985b0fc42ab88f5876e0f32405c245013623d41f8880a91eb091478d82450136202e315899d0fca1f9c16d4245813618ac53f880b07e223d46169131124a22fc1318557063608048758f5d1d4e147c29086990d2e0934209867d232a17442ea824514f130b6405809b0c560fc447a831b18ea1c1461688be995317d463cc417097d31d6416882f15f640945394c2d863637348c98141164702747e9917492ab12c47ac48f5813618ac40589c3164620b441783f111ea44c41048955013a080c19286e3079240b41da919b1e3d2c8e18f892511eb23d487f49558412027410183250dc60f241da8f1f0352416461648fd9c0e111428482c491eb)))) (q (q (q (ReplayFast.packedGroup 6 0x138627086ba918312d42898b728d031a0414548938aee17bc0ff481184c6174c2b982011f451b362a082368cf3156411a46698b9210541dd847c8b67443c88984748b5f05241de847c8a2b156411b43118a82372a144c26321b243c47ef426183fe1c2a109c5791cf507fe2eb845708061ae435f842903fe1ada0dfc2631e6e3f7a0a7c16b02e201f40a84145837e053c0a2821302960c941048333062106fe0a2821304e622b20a7c679029e06fc1798e59051218cc13085b314a10a262ac8579028a0824109814b064a09e44ab903b04be171c13d8cbd07760ef44868f030f261d0c40288310fde176420181b90ade1b320dfd1ad0289053e0a282130a2a052c0a785371169053e2f484850412052c1928279116a255c0a7903b077609ec2d78e3a828b05144c98289063619a44088263028a27c420185d7037d204633c8145120519a633c814505ce240a144c6690cf20a2472c82f310220cb43178d3c9023084c14488c0882b09d48c44289851219e40a28a0f0916240a144c31b042612142f8840508ea14fc12b86330cf20514481889313c60b9c1318f5d040243ac2ba809f0d321a5c290867d0826092c2ea81b70512105450546798426100433c45af9e06016402180550b5d202e38b8e468cf3202c33c8327102218bc1978d58902319e41938811028a0cac49348118426230433cc2130802051449483270cf218bc0a2881108c6246c6b248118cf2084c2ff84050be23d5c0a28a0f1412264c2a9860b112519e610988110cf2202e0a289288cf317ac10986790bfe05148ad814513e2282420184570bae2bec38586b90d7e1adc27b84fb0852202c50549298636264a493c4631aaa246e22b89f0922b095c29f90a88cf3051410985ff0bd6456c4088678921b15241dd83bd2076009233cc99311262824257820106362bec2a9870d0e0a37341818141116a0ecc33c89e291fb17a42e5470386561c0a462c457066235ea460c5e9090a0cac31441ab9cd606aa334c145132518a631286690c5122d6202848508f921c62a4847a8a2b0ca428a4815806600c4155476d8ad21b12334c5790c65145638184850c6615e428a4269869e0efa133c5c10c51001e1348267000e19a40cd43719ff20db41d2859c842705144fe419d86360c7c479414586e2084c0ce8145062e08242af903b062e0c7c3b68f24833b0dc451a8145828a0dc472c82f3033a18bc6998325042516ce210845708c6353a1b8c213028a06740be4213828a067431782130842115c2318370842720540a2819d042621c42d989ae90e3174c2d9896510d3099418d883da1b243ca2d9c5d3080a16ca40ac19d139a06740a2841112f1123682386f4837f20546e081be891317bc7544145833a051441e8273091a21a40ce887108ae18bc2318da3091222b60a5895690e32454173831f04864372434c62f08c6294c497845705ce0c7c6bd8d4f1aca3e3c6ef82c1060e200e6768c9102e632d2246c83d033a18bc0a28463091a200c40282b7148520f60ce862f028a118c41e886910e2123622b848d1b4521c648a848b135d21a652989cd0dd624ba41ec19d0c5e051423183311af6115c4d7883b863620ce1938d58902705e4607471382820edc857424f8a063fb420b85f4828b06742f8824f080a05142e985b38d4e052c30687150c6e37040a083b70c5e080c864833117fa36ec4d0809f1105149e18d8694828b149c545883b0d4e05240a2883d1c5e052c4e681410bfe154418d8f130c0a097c131870d0b9624bc36485cd150645ec7f645278bfe1a9c0a0814b139a149c49782e70632098c18086970d060a1c0cc8dcd0d421a743878557067a093441d883d0bfe2bec541809d1a0639ea293cf5715060c6c57d87051b9a464c462448b8ba6122a275c4eb0b661bb434e87172011122e17382630632122c20984eb8a56149a245c7171ed5093e0ce824f0916154427585d30aca28d42d344eb925e4674462448b849e067427589b90916204c0ce8a6b1f321c4a409c62f064635a2275c31b0aa229ac1f7c5651f91093e53385f1055e084c12783b9014e06742458817076a14fc2a488130aae18bc609809d064a393c12c825b175e1b8c78f8027015601cc0c4818d1a2620cc1f784eb00de3aa46d381151d92416c6ca48338b3a367c7d58f6907223622127c213049e1804104809d064a393c82285930405093e1278a6686bb35946ae841b1875093e0ce88130aae093c2f889b90646082404e90ff1c9e1b8c0a3814304b2096c0d3835d0916205c7ac8ed30b1a0f4447e845086bb010c083806f06ba00922d7c46d05410c562dc84508543112c224840706fd093e17e8213833a0cc4317848b1af906760ce8213049e0a842d7826188c6396417986331662353c22b891504c22592127c2130b5e093c1db819d0c6642a4419886902960c52434c8f3233a220a419c31b0aa21814386870b0e0a1c3c33e86bf1b9a18e4494887310d1205637b912e90170dbc75845af833a084c150846314a2115c49582e70c66230451b8d4f013e3e3c0528c0e854320cc1274213833a18cc12785af0542202c41988150802118c4d7894508ae0b9408082131a9d205673a8815106b052c79e4833876e42a2405c5af049e06744054815935e268478089c6901720cc41a82b713911c0e2f484850c49193e0338fb68b5f) (ReplayFast.packedGroup 6 0xa5c57d82b70636276a227ce4d048f16e431d87b9048e28e45318a32848f091c3dc863b0b72113c4e08a63139520ee2dc8f16889f1ee42dc8f17105620a43db8a68848f1ee431d85b9048e2a245318a7a848f0a5c2b3883b013e080418d825115f6113c123483b8f7218ec2dc88c314c622f241ac64f0fab03441fd47b99e8a283431d853d140918ee31d8a7e8f6f0c8c373463b8c76277c2dc8f17144518ee54f829706362bec38687050e1e19f46e6863910e6235a14bc2970b9a1edc31d8a968f6f173414b85bb0f721edc4e947b98b9a0a5c18d8a711196182c2a88a93142a02741db8e5115011ede4568a708df7177c41e463b8b9a0a5c2dc8a151502298c5384617863618ec8c944f3813a29aa14bc1450c2e0a5c2e685b50f721edc19385d3103222544f2809f1eb61c5c35c86bf09e61bec4ca44f38fa61f54882911508fe27cc20184570d6e13cc21448199e36443463783ed07e600d42228369002e45c403784f503de13b23dbc7b90b9a22dc30b86070f6d1ee62e685bb064622b440c881b13fe1b9e2af897c8c2f0a5c30b81450dce09141bb451d874607d428e46e7828a16d414b86170af621942e684810dce27fc4dd88190abe3d62373c617028a120424182970af617342da89ff148a115c63783271e1a091418d8d648c2f173430b85bb066222b453946178b9a185c69189d48c2f38dc41d42978dce185c4508145052e1ede19885cd0b720c9c41a831b137626543dc87b713461a9c04f8eed110a2ff241ac8351ab11b9e30b85d311423dbc38b86bf028a173419188cd14da27fc40d88190dce43fc1048a6f0286445a37dc1b70df5185e14b85cd137a228471b85b9142e29cc35383310c2e28f24dec2970b9a213c42682b714e525f68b88f58919b16ec45646e78ade175430487150c6e1c64363855109fa469430283350b05185e7768f2088fb093470f42978c0e0a5c1228144852f05142e688a1052e11f42dc85b50c2e0c6c46689bd09fa1b9c85948cd8af23fec4be46178b6a173413e85b90c2e15f437988cc8c2f144c4de825109fa34a46bf8d930652185c04f8c14937b284c5318a6e92fb27fc4b6c09d12bb157c53548cd93762744421c5791ff50a5e2e6829708fb14f453642978b6a22842e682970c42397c528853f0a2617342dc884312fa25744b684fd013e11f47768c1490870b9477f884510860adc5374297914217342dd8483090225b420882e5137628b45228323052e027c0808083223122862e681451142233412285cd116e14f62dc85b5090214f47fd42979e5a0a5c69e48af864e35aa450c5cd028a231c2e685d31c8622dc38b86b9112a403445788a108063d2a4d8c5b50d721afc2158dfd0bf120d62e689bd106a26c428f857113460c6c30287051b5e3daa4dec9b10b9a15c451649b18f7a18b42e985cd04fa182438a8dc10c6e26c440d89ff07e2348c6178b23028236ea4d8c5d30c121c5431b8dc10e2e1ae42e685b9106a26c418d8dbb123605042d884770d4e403c249849b13e6115c78a8cd2936326543dc87b71109093e38c87170d921afc12749978a9e140c4cb48a98ace15a445449a58afa18b24cbc5830d8a1b8420b86bf2021252638686c721651ef63038244849f174c12747bb938e10364d2831713b2275c2a88e791362103412285dd132e26f44a486090e321b1c3dd87bd1e3644342af83e1092e0fb42c2910f222a09341b4820722f927664cb8c751379269673c89b1081a09142ee8997137a25242d3855118ea275a4a4c5711349221678d910d204a4662206ce791362265c20689d9137a269471687190d8e3c6c1f083f113ae154473b8884881b39e44d88997137a298c240840d1de2044c72e89489e6f0f8478d4e8f8ab23a3a781c08102a13bd61f883c89de317ac72f888513ae269404f82511826364c6934ebb875a421275ccc1302ee3252758c2e70bed0d0612883409d3b15943074e79932e40344de4e6b8d5a0f7a72dc1d5206138ee2ab85a10b3e0fc43174e37848a18ba4d5cf17135538ce74e903894cf155c5334de9863637a270cce330dee37a66e086371b723862460c4b311810d6e1ca835a9bb317fc6f44dab84ea44426b1c19120dd35563008e369a0700ac82e4cfd9fd63bd2159c26505663aea622c4810a6214dc5fccffb175f16fc23a4b318906396a12bc2570a7e384a541c5e71d6129ae1f883cd07923f0c1da90932039299e1f885a294cb155c2ce90a70b4526be1f88955094a060c4d74a6389021e72529c5211fbd29461958624946f01ac51b4a4f8af24072499c4fd09f624ca188d1670bfe0c42526c50909a5290e20b8c44946f018c1fd4a35813a08c2513c62b144d28ae1f09190944f120c7ff4a0b84020bfa504c449073e0a824d0c31b1341278e1ab84c2850f0a1c34b49af88d2155c1f883af074e44e480e42b585ca0ad24d0c5d9107925e605e863e92eb04dc0b4483d84ca20f24b5c221027a12a2110c4a9219e12aa108c2110442152a4b2c0df225913c62bb84f092ab0fc425549459dda3922495c09707720f32494c2092025249e2f6844a835715542e681aa923743642d340f381e604fa35dc0130d7524362ac859e90173d1c35c880a89e70dbc27b84f286230c4473d49038aca3762143c683050d1aee02a80f88d1700d401783ce856706e434b868b0565)) (q (ReplayFast.packedGroup 6 0x251429f86df08ea28c236fc5b504d20d644a28561090609141bb8247052e154c2dc850312be36fc12886df0c6e265c57d85d507b9257e44f8a63111922a6123814504d209142da8359048e051445082970b9a189473a84830902144c52384fb1afd22863158d048db315e436c4819864e28d23f3c31b1c311b0e2af8e228d8339b457d456d8bae0de42b688a089bf093485f444587460dfa1acc29706b22bec1238145062e09a42228a07105e20b418d86e71385111614b835915f609a42dc844512fa257a222c5b9052e0d64123814509be2bec222831704d217342da900d063626ac78b89b710321ade78087ba88b709444cb444584d216e45108a7d1e2e0c6c4ee435989be111413482470e161afc35b83590d82116c54546c18d820d6414b8553088a1c3436385830b02093451546c184d222a222dc26914be403453e4359852e154c222870d0d9212fc1ac83930e161afc363869309be09a4123827d1442020c50e85d50ac638c42fa85830b02075422d80bd1a05137e14b8553136211141348247010628742ea814509be1b0c37a8ca889bf1b0412382691362020c50e85d5137611144de89fb08fe1b043f387e5222a27b42b684df036e44124dec70113d926ee4d88269140d26c61238269028a173471b896c9353155c1f883b7078d257e18d899c888b0a5c12384fb04d2111450e8445010523562a483c6888b111441ec145048d111614b82470a0609a4222883d14f9111646a84f70b9a16d42bb83f109da11144af48d5907a0a5c12384fb04d229e241ec247052e13ec2818269107a2a6c63a8297048e13ec1348a87107b16e4353814104d2091c14b85030b6a13dc41e84ed0aee23542a985b91e2e185c4ee483d8b9a111488648338bae386a31ece370b39020e13482610106267471b831b066220ca130c2970aa616d42bd808304d2091c0a2863d0af626444a2831b13de0984302463d848a3fea041c2690b7616e42da897d0af618f44fe832313460ca44488953128a09144f7883d02022784041809f178d268e3de8e7492fb21c45034945890623361228620916f21c44c646f189f61bc2450c4fb201511f62bb8ea91c7606dc23e484383be0e4a279c5d309e5103604e916d04050c3e12782d084d3210c12381450ba6181c14b855304d222dc30687190e2e1c5412786c90d7e18dc6548afb09ee0c5c1878f3b08ae105c20686070b7621da31ec5b910e1103614b85cd0b6a22843dd832f113615dc63a84ed131e111423f8d6e861f0a5c07e830f1dc2250a187c5bb054616e418788710286254c3c88209222d09a61238843028a16e4134863d081a091c14b88b78aa6174c27d8e430e321c5c36486bf19511036438840c8c7b09a412385d3052e154c42181450c1a1c6438b87150d921afc31b8ca915f613ec18b840d1042207c3738a0084d318f412385d3052e154c42181450c1a1c6438a824f0d9218dc57d831711420a5c12385d30aa6183438c86c90e2e1afc65484f7049e18f42dd85b5116e280c3e587cd0aee43fc2ac90b709da051c13448b7852e091c2e985530c1a1c6436487150c6e2bec18b824f0c7a051477088a79046209c37348a193223b844df463d8b7221c41238843028a174c30383311142183438b887b0c7a403443f48a18c0e0cc41238297108605142e98fe11ede1c5c31e889b18ea263c4c6847f128a403a44dc999201a26ca439c5710ae621f2438c14b10e213fa421c2470ba613cc14b463d848e115c20189b089e70c6c7108afa88b3093453343dd86361eea0e0c63d03810ade7ad8888848f091c2798a69052e0f7457d84591409091e2798843056e091c4e547f98bba3dba123c2970aa6091c4d48e4d0e321c54364863715f60c5c3fc483b8e0a230c6d78f5a856f20ec3f087e3056d13ce42184f310be21844ef82b714fd210e279884310e629fa44ac60f0c1a14a4737487386360a5c57d83dd8e0a36bc1ee4843863613cc14b8afb0e0a36bc42188d71c9a229a421c29706362bec3828dcd09e6154c2dc860b232605043538a2289e70a5c279884306362bec38288c31b9a210c2798a69063616e48c981410d4e2832421c4f30b7629a445689ca907b119c4ab44f3848e16d42bc862b1ff617342ac84f314091fe6770899a8f7318ac421463b87e212b2270c7191eb5113e06b81171ee110b6337869084ab138421642478c76095414b85b9048e2bec50686a702960c6c4e54247848e113c2b28f1c8c7729a412ac255140a0954123844f0aca0a5c30787150c6e2bec22cc317105220ac18d86e713810f767ad88bc84ab091c227829707ba095457d87051b5e3d6c31d425587ba16e412a814b0636116231dc8b3201a226a22cc9b5201a266a12ac6a704a90f762b282970a9e17742d383dd0fc21f8c15b831b13350f7614b863b0a9e15942ee85a707ba0de422c85b50b9a0c5c40c445990aa214c15b8455863610321eec63b1c5a0a5c38b86b90e321ab4364854f0bba100c13e842d085200ec22c8455082e12fc26184f907ba234414b854f0c7638b438c86c90e2e1ae42ee84030852105c261845508b210b401d86ad0aca169c18b85cd0b6a09f41ee881911350f76015856521aa027c72d83e307b918ee31d87150c6e0a5c3fd87f915f60adc18d89a88c773d6c453444f947e18ec3828daf089d18ee53d885d10b6) (ReplayFast.packedGroup 6 0x2bb45538adf0166047c719487589662a5425a8a9b042613ec31688c090bb038c8254631848a18c242dc3ab07f920f62f883290ffd20ee1d685609073250449a84fb1275207e29c85410b3d1ffe24186248feb0eac74d846c8fd7051407f41c78046071c1bf47b7882a371a3d9c7b50f561b5480687b28e23367c6ca83d718251b7e2f484050d810b2e2b882ca8dbb15ec2f388648dab015402c846887df15441f746c18086011c22846a98fee1fd4012468b8b8237e2342c4251929185e19c8d588bf703747a045e38a9214e434545cd85724474125456b825e3d9a109c0ff042629ea2a6c2f31a79084e2a68a9f0ad628fc23f8a5d0bba217442d8a1f04260b6c4ed42138ae2182410987148b5736ac26484ee8ad715ac8108a1e8ad7052c4ed856b1b92153454f814b13b6050418b86948ad718b42a6c607048a153451f853f09023fec48a83770b7e17ac52e8a991b5211dc4c3837908ce0404642454d8902443c3038e1308f229741228377147e2a641c2837911a628fc7768ef688fb05d45fd4213863618dc6dc831b0c6e37041098dbd1279084e42e885b204a2bec54941fd9c861b3c2b540ff94d217fc41c883708fa283407f854d0aa615445408213151103fe50680ff03fa24b207fc0ff0b56272a275c5dd09d516ae87588c28567178c159456d812e0f3a181c4af0aa61b5457d41fd94d244341ab883710724094540832701fe272c534910d1e360e941b4834d06361a9c0a086c10aa607f40cc84c30d6a1c2c57d41fd813a03fc4e5902303fa0c0a2b0c4b50966146223ec839106e15842a98a0d150211f4812892c88fb03fc4e585610a4a147c546831b0852154c5408a0d0ada2a2413184eb05fe17442ed8699150a19f4284847d118515b62a88561951a03fc4e5831b0c16230a2a7c5510c090df627a84ef069e0df2143c2631eba0c7414344df854a07b47c943b381060aac15381f31e45090663b817717e9073e5f5817718d903fe07f8273115a29a207fc32512ee03fc540855d09be24b410482f3063e0b8412088c31d6a2a242bc81cf0bce14242ae8ea909da3b2c371914a839f230c4bb8a850372073c68040ff864a03fa120c62f063e34ca07fca0d09be24b425d84af0412157c3718e4f013a066481a82ad1f42158454690bb12ee0bcc4618ee505c2154c18f854f1f3a2fac68083b30d0a090407f456189be24b418f883b15f5153e26f892d05c238a42bc88c31d6a2a2226fc40114d1116e03e802488ab17fc8c544298b6216ac18d8359a1b2246c8778604852f05145464269810600cc01882a884c313d428e84ee84af39b450542478aba413a0ffc62b1cbd020e13481ff06b2091c12b84570bae0a5c041855313ce13ec2fa86f704c218dc3884359848e0d642dc854e84c316e445b41ff8b6a0d6422a857b10ca1364134824704ae0a5c2a98261028a1fac0ff870b0c0a0c5c2144455848e05141348a2f048e095c2eb8457052e13ec2fa86f70c6e09a42a98605062e1fac3f689e108530c6c373899e84d3091c12b84570806175c1ac82970b7216d40a2856d04d21ae435f84290bea40441b784f7150611541308a750c56293a22ac7b914c62862134c247028a0d6413485b90b6a115424084750a7e233222ac2970aa6091c12b81450e16181422b856d08b6115414b824704ae115c0a2856d0aa6208440f82610bf6181222dc297048e095c22b81450ada09842a9870b0c0a0c5c1ac85b50af621944d1845b06520a8c373445b848e0a5c12b81450aa61c2c302831b04d2091422b856d04c21b842e6896d137e140c859888088b330e420e8d5a84c30d641308a0084af091c12b8144839f336c0e7425786b2185c2418a2708b209a42da82571e8a294212bc61706b2289c1348f4506b2185c2418a2709be116412382970b6a18841bb82570ac21aa422d861706b2289c26f8247052e0c8c74088a71405116e22d80fc8d5317542ec896e8c2f0d6412385b50c2e1aa40a287b913de1ffc40087b68d8b15d404f90d28d53091c2da835908b2185c0a2832b1141185e22c82470d521b1430b89668d531aa4362c297048e137c22c83590b723a044a8854f12c51aa62dc8871149119ee5f88c7302ee33322fdc3170dcd137e1ac82470b6a137c2fd81450f7222aa2fdc359048e289c0a244df89be17ea30bc411136517ee12385fb0289153e531814489bf15f41ac82691e8a20f429e8247052e140c1ac8269107a185c2b3854f08b216d4455894510ea176420882e511023fbc80383210332137a30bc5b912bd11661ac8269048e0a5c2e6814511520ca412284590c2e15f4281867b04d2091429e83588cf722ac440848306360ddc28988ae8c2f1164123814506b216d42fd87b9144e22aa2fdc269048a0d6429e88ba88b317ec123814504d2091436f829706b222a419485cd0b6a11642418a27128a0ddc298853f0a26185c53a809f09f630545018eab1256029a30bca270aa622d40a08617113511662fd8247028a09a412286df06b222a419482970a7a15d44d68a49063615e404f8afb0e1a19f47c1845913dd17ee36f8575048e0a5c2a982af04fa140c6df82510dc21b7436289970d6a1afc33d84170baa13042fd81df0d52062c7d48f7a92fb00f472d46df848e0514454835906521b7c13482450a7a289236fc35904d216e42da8483144e))) (q (q (ReplayFast.packedGroup 6 0x7643c182ed085a066a348c1d9007a07c410f9035154e09f4176869116a6009c066825d0b2e166c5a59033016e190a4bfcb4b07162d221cdc38707360e3c21cc4391691256e2e385b7043a0a9c81a478384fa40d457e82830f0523363d38b510be6215e5a684a116a51e9e25984b5207a2d4a3d2c2af05623cac56b478384fe2b2c0b08b368b072ad47c08aa689f30cec58b44bf9daa2d22196c0ad01722ac214bc4fb09f2084a149c5831c56153a0e8c293052e07443d287a7062e1e0a149c293167a0a4c14b8b45064a0cb2149c297096a07444c284b312fe0a4c27b84bf062e154c57d870d0d8e215c1268597119a26224a7cac706762b1242bc5450a660a5c25981d112fe0a4c27b84bf062e2bec38686c90726066411a85430b8a02740ae847b140d12fe14b81d10f4a1e9c4af894f06360cbc59a4293852e12d40e88985096625fc14984fb13150a4e14b81d1096625fc2a98857062e2bec38686c9072612fc0cc895b052e12cc4bf82930b8e16dc5688e9f11d1256e1ab82970a8614cc0b283cf12b5215e14b81d10f4a1e9c59d87838636257c4a741cd896a12e40f581cc84d304ec7394081806212e425b808101be00920e8c1d1064a09a20e8c1d1052e09a4149832d164e0b8469b46d3896a12e40f781cc84d309a459a8293164a1e0c4cb88570da6257a42bc2970526215c59287830f02257a42bc5c7164a12d42db8856932f0a5c1974783808601144d5426984d20c7c3c148cd8ac6160a134c1d10eae171c0e8854504d20c4c18d888a84d30a4c2e38269063642d44454857854a0a9c6ee85fb1355074625a82970972074442b832d161212cc0dc8a9121ea268a42bc5c712ae12d425c829703a2265c14b84b5119a06e442b90b493572b541588b0693471eec0dc888a85270a4c14b8fcd1bdd265e1998b08930f10645a6439b872a0e6c5a6493595fa067c58548b7896a12dc1bf47838f020c6c3c142939c6e261c14988b7052e14ec299859f1a5a04d449a4987852622dc14b853b0a6604f44cb8987027a14ec299849d1a5a16824cbc13d052e0be4036846c930f34b42cf4963893a11b2466c7a710b206e43ab4293916e0a4c3168b72852723344248293006612d44c38631167a0c6c4b184f910b2257c3dd4987896612d454d8a9509f6084a466c62d1199259e5b98b53097a2c12466c8b709662dcc5a98b05097a233454a495f8a8a171c4af48b7896a0a5c0fd84b31efe1462457c3af10e9201e29d85330b3e168c403883b83f620ea43ac1f90ac1213e1738ea6852f38dc427829716e5213e457884f10ea12cc25a81fb2052146441d83af116e087c81e85c70b6e37844bb48b783f620ec29d8533116d24b618f831b11f51e0e29d85430b8e14cc47d8783216d22de71b85a2915f213c2a28533096a22bc49682ef12ce0a641498237116e42644c348b7909e22bc49689670526066416f8297096a2cec18d89630f7622dc4ef4987896612d428c903d075e24d24bbc4ad0fd5259e457892d0a8a14cc1938238926b3824569492d909e21d42de85450b8e14cc4248235125a398c097833105b922de67e8392915f0c942e38545062614cc0a5903b105e42d2427c84f115e38dc40348af909e0a5c43a88b7115e2bdc2cb8af8915f22bc19b8b2f0b2e2cca45bc32512cd21860f58634909f12d425c884f0efa2182457cb3b0b2e2cf2430d0490b7a14ec2a185450b8e14cc16a8861066240ec85b486182ae43a4198484f90ea14ec2998861109e168c45b88af118712645b848afa09216f42a285c705aa0b64096818700b6257c198484f90c221d42de85c70c5e213c46182d505b224d422288ae926b15142e381e101c60c4c19848c38c5e21d449a884e90c321842a2853302c608d245bc53b096614cc25a85a30b3e0eb40f7851890c30a5c43a88b7206a3cfc29d853310c122de01990490b7a14ec2a185c70a6622dc0f8863511860b5245bc5c70b6e0c9c15385450a6622da430c59f0c5e2c7457b884f8a7614cc2cf84a30b41213624f8fe88c7b00cc0f88e86887312d425b843907010a5e27b8875109a0a5c42784b3152e13dc31e8e371f1518f6259884f10ea13dc14b893d0262218431e825b1d0918f629d8533075618f2430c25910e9213e14b9049109e12d4430896f8a76150c2e38533216d213e14b884f12cf21d42de85c704b218d474b484f909e21d2430c85709f6217a427c4f7109b14cc29d884c852f13dc29988750a760a5c426ce370b3d0a5e71b884d096a218443a84f70a6614ec2ce81f7109e0a5c59e484f843a2c1425e8b5310730e946f7429790ea13dc299853b0b3a171c25984b50b6e0c5c18f883905e2205474d8296909b21d427b85330a7638dc2ce81f7096612d425c8a91109a2d7c26d81cb16212136259884f109a03440fb85bd0b8e170c25a85b7073e3a147418fd71da9258e259884f109a14ec2a185c70a660c6c85b89d490c3216427d886092bf42d4189493d896a12e43be8fa4925b1514299823504b218d22b6c5430a6615b2469c4b9096e24b243ac8750c5a234a49dcb0516660a0c569493583de18d2222c4b5096e1112469c8c1096a234a496c43f1c7d234e466850309f22a72466c4b3096a44a454b48c3a16e0cc245bc23702be22d65898ae915ce0cd457248af8b7a171424d84a1088d22a619182a4914f) (ReplayFast.packedGroup 6 0x382c83f810b059a186c1f5827d053e108449a81d11d3a093c22e40d5818a2d4c24d8b4e818b000456580c501ba036406a818b0062234c076418b8b7a171402180470899035606c8b4f086e031656b80d500022b2c2a185c502a611ec2a18533018903b60188e2f0ada27f206cc001159641fc56b80d91c7e054c06a40d980022b2c2a1853301b22bb4062c15f018903660008acb20fe020456b40d581022bb2062c3cf13f902060008acb02e605dc56f80031569012606e8e2e800b037482f400380820202000c00100062ca407781e303be2c5c4ad8afc800301245a58003165204840008ad701ae031455380d501e21964002866f017a0bb458b8b0b127a073206ac00316520a0c1408afd04522cda062c00115ae035c01d80491696000c5948121016e0014078827d05062bf479f903319c1001606b803b1696000c5948121005212d425b86530cb21974321838720660e2c5a483810842040c15782b10da62c2a000c0491696000c59481210052010c076818b0cb2066c0008ab5007218fc324800515fa0a0c83180f115be035406284b9096e00bc22d400580922d2c0cd802901da000c594812100022ad401c863f0c92062c32c8043097212dc019800504fa03c406a80d9004a2b7c03e80c5a1362a9a002c00301de256c58b80391652048401484b3055a3cfc5858de716a100060248b4b0336062c32c80ed0086000c5948121005212cc0de8b1700022bf4019885d15be0364078827d05020ab479f8b3716162d441148269154e19240624001831619640248b4b033603b40018b29024200a414180f10002001474541bd80062ca4077895b15fa418c7728ade833702a405880b70b05062e0248b4b0cde062c05e82ed162e2184585418b80922d2c0768003165204840148643007a2c2c0c5806d0c69062e0148049169603b40018b290242190c01f88b7169103b61c38397071610e45a64049800603bc2e385b700920c9c153404980062ca40c58aed09f2012456f80d900062ca409080ed01e2196433780ef12b62bf425a84b90efa3dec585418b80062ca409080cf0316066c58581cd127a04b41ba81868317012456f80d900062ca409080ed01e219643268b1703160314553418b962e000c5948163066a2cda076c04915be000c594842d024203bc01484b3096a12e425b828305022bf459b895b036a3cfc1148b1700da2d4455380b5206e192c7dd839a8093000c07785c70b6e03b402482a903164112024c04915da03b400180ef0a8a14cc4ad8157046d062e02481bc81db01240aa8aec8093012405680ec8093000c5948121005212d425c833706762cdc58b821d02ba1df457e8aa716160a0c0c5804912f910b625984b503a6079c0f18b51162e16641d68516800710b4001841920862d32216cb53000612744c3437589462d4a0dec15715d903b68648ab4818b02d481b40af817e10b2001c0af0cd600a40628b0b007a0bb40018b1703ae0dd4576811f037a08f455a80bf097e0dd40628b0b00062c5c0eb803d01da00a445344bf80062c5c0628b0b005200f4057866b05da075c1ba8aed023e06f411e8eed156906f65a5878301da06f2216c17515690dd6057866b018a2c2c17686490a8614cc0498aa702aa0f1c71f841910ae27f2001c0af0cd6031458582ed0c92000c55a8375154e01cc047437580062ad41ba815d15be058c0ba8aec86eb087c57e80c5161602bc3358374800702bc33580c516160bb432a804100062bf42168aed023e12fc017807b1c5e03541118b37050a03c225fc0c5161602bc33582ed000610b457686491eaa2a9a001c041015e19240198849043e09f45538003206e045c56f885d15ad10b6057866b018a2c2c57e842d06ea2a9c057866b018a2c2c176864902ae40dc56f442d82c60dd681f8b3685db2d2c05e80b701762c5c5538aed02c6087c59b903f15f903b61c3842c815f02bc062c1ed0c6902be0628aa7005e2c2c1ba8ad7022e197c014803d097e18fc07785c50b8e0bb458b80b9015e2bb455a804100f6055407644bf896a12dc1c3842d10762d441c7839b86fe2d22062cb0b06ea2b5c08b865f007a00a42de85c70b8612d42db80c5073601ac09e8139169a2bb4059863f071a3ebc25f40c580ce02a431f842d018a033c466442d896612d43d2439b96160dd456b81170cbe00f4014839b162e10b45a7439b86ea0bb456b437586ea1a4458b437586ea02a405a80af0b050dd658581d716820dd4585803d005212cc25a87a70c7e0e1c1cd47a78a8a048c5a69051065613fc17947a5a0da40ca3c1c4b3096a15f42bf851316a11a460978d2d06eb0dd41608b408ceb11041c2465f83ae076c58b87a716a10e6e1cd906d16a10dd61578b0b007a19d432f80290b7a171c2e184b50b6e2b5c08b80d7020610841768b1703ae2d3c3d2842d00ce02a43c18ed50c7e2ad45a4823d06ea3e52216c691085a233655a817715d91e9608b80d7020610842de85c70b8612d42db806b027a3b545a68fb116911e0e2de85c70b8612d42db80670152031476a897f0c7d1a462168aed02e63b8c56f442d830e125424c8b4d16960e5c4bc42ed85da364c55a42ed82ee2bb45a78139019a061c24d8b5284d300f40ed863e8337066c15787a51682002c009896f0655066e0cd87a7119a2d442f982691699066e3488afd0316)) (q (ReplayFast.packedGroup 6 0x219216bc09f0e650b4678d87c6857b011c0218177190a0f5c64542a980aa014c0c3420d808e01046738bdb07ae338a0a6c009041a0532151c2c90b95072604182a8836b04bc82982bd021604442218fda8357002475d418f97322ec42f98bac80c304dc873405f9fa63f0c1e482350996430a02ec5d30bb629da02dc3910732360a028c083115100d666b833b1a7900ce1188237031e06d2018c0091bb6080a017c77d05b1003e00e83b912562c7c1e7400b8a62150411c40098356002427b805b00be002c12e8031001e0174019803500c200bc39887dd04a21f3c02887d309aa134c2da85311e8a251417d8ed70fc10146017800b0fba002428187e08013002c004802f0fb900260e482a3001100be02d805f00160974017803300a10a8e4a48fb48393016c02f800b04ba00bc019873100a3157c2f182348063003c01a87e5221a20b2006c55121d5002600587770e4a094402d805f04ba003c3c08009014600343b1809f17d2186c5f3400d8e4a002402d80a300161ddc128805f04ba2f9404f876280170034005802f006a00c42cc83c90ec100c60178559006608d400585e30ec10036007800b0f0215e4017803300a21dbc00686f70c6e2bec18b831b208a45b43ae855919790036005877b001a003c3c090df0eb217ac3b5800b001e1e043dc8766801b002c3bd800b09ee01443b7800f0f021c94006805f09f61dcc8c08a83036e07241b7803115f61c3433e86ad0d8a1d8a018c00b001e1e0418b831b1dd61d72005c05d00be0bec005800f10be0b9c0078031006a38dc6a1841d1869014601980350b6d002e0198035001616dc02f805d05f60a8c005805110a600340e58753108e154c34787a105a243ac3e142d18bd60ca475240518ea60c7c2bc800d00be018425a80510bce3aa4276884703922bec3828dcd1eba1f0c2ac8cbd0652407c1398ded08820b5a005c05f00ba0bec15184f700160b44423400b8ea60174005800d006600d402f855500a2135c0e588530b6a16ec36887a105b2043451380fe85a30a8c3a9831f0ab22bec3828dcd1eba3a8c3e142a385ce0a8c3158a27006230d401a8d4300ba0184234841b1a9d0a8e0a288368337066c600400f801e15f415182d1083e0a8c007855105c6160c17b83b70f610bde00782a305ee0c5c2a7870d0d8e154420f855f005e00d41e583e11ced0bde2af802f006600d477742e38546157c171841f05ee003c2a8802f006600d43ae860b062e3bba2c1c31d0c15107e0078565006a1cac2c187451e521d4c39285d3083d160e007830f0ea50b8e151803505c6443439e42e38b06003c2a882e307361e122c1c2a3001e15f4168c05b005e00cc02f855f0412097411a42a38b06003c2a885650fc2174c16885a70e2a0c5c2e182a28b071e1c2c1800f006200bc48183170f96052c0b745c3801e18dc7da45838e621ea4007855107370c6c30542f7801e15442b2839b062e182c7e487c285470e6c3b041ab864e0a8a028c55505ed003e3268583001e1e1c2e1878e801f194c00787e10b8620a2007c00f00a20e6a007c1ab001e0c7c18d875c83571cac245872480a30c5c007872b09160c9c392400f8ba601440058009001e15cc2d385530fd62b243d487d3091606ac3b0465384e61fac56488ad0f95193601a87dd221a208a2c1c58300b6017c12e86350ca61efa2c1c64d006a0b8c3f589a90e610bde019803514990b8e32682e30c6a0bdc3b085830f510bde01a910c85c739142ef82af00ba00d402f827d05ee0b8c88687e085c71c5c35f8031006a0b8c2fc84531861193632686350f621cf43b38573063e41941268653864a459a326c6350b061ec231fcdcd1b5e225231ac5df10d1183e6d8860e8b8700bc01a83b7209916de2aa84d28b070c8c151454580763b9a28bc17918c50a8e1cd82a289f332645e98c5c897f157c11a445b8bd23e6a21cc3791c2910b62f8808304d6115220fc263063a246a1cdc08304d620521c0c045008617242df82dc83a3426c1eb841e833736141eb8d80815f150c29983ce80f701ec05980ad15423aac554407b80f6066c0548f8080f712e40e884b50efa02b403d8381065a2adc00081d1015e2afc10f8aad097a02a455784db073607dc560859b04b90e6e55d8abf096612d455985f3151d0e06056807b065a2adc00081d1015e2afc259821f155a12f401780a9096a0eac1cd8aab07022abc26d88411d0624f455982b112f50e6e056807b20d22af21c0c045039a3a0c49e407b80f639940e8432d896a12dc85840af875a02ba0e8c32d017e07421bacb7115ba41ac57142ed871e190a14fc1fb1c79093e25984b50a0613f44204049808601220e8c0b901662a8a0dec03f007a2c320cdc0bb1571049e5b48adb16b503b658c833b165503660fd8df081ab14ec2598533096a144c43a85a281032d941eb8b5a8003000441c8081000103160968186815f12cc25a85991cfd02062a18203096612dc1b5400385621e32000c001018a2d3c2498b52800300040628b4f092e2d4a000cb4d01aa2bb40628001159612d425b8b4b094e0e5c05d80af15be000c0ac8ab5154e426c328869f07ca0f5c0408b490cea2b5a057c0d515da02bc0a080c501aa12b42538aed169602ec5a68397024e00045658aa702da01d404780810c96194456b8b410cda1af434f812b01ba) (ReplayFast.packedGroup 6 0x33fa519c55f046d28be64b8c6b0afe3232516c57f1afd28ae04e8168944b15f44d84a118c3e152a48dcc0b196605e4646486990d2246a43ac8d5104605cc43a893d0afe325a4e8c57d13a2284409b864f08d1287e50b8cd693a3284409b908b08c612542be83ff13a2271c05249d1936e274250ecb91176215fc5d44a179e0e32b24f6c9ed185528465088463092a088a508c57d07fe118c24a89c7137626dc2be8169017e27441d78861026223324e8c8d513ae27442bf8eda941b12547e043ff875612441ff846a93db31442bf8c4a93cb05d45fe497d97aa25f40ba8173177d276e05f88cc93b330ac20e8d1c93a33b7441148cd919a27445e8817718b5275e46a882302ea302a4eac03d130e2e4468e8d151946076411d49d182ea05cc5e3493d927a328a46accf31989214e4298c10878f14cc2a183c689d32a0c2748f1911a910fe13882a6842f132410b81a9087e107a42ec03b10b9272e1d39134937701b44dd49c780ce018c23449bd875e146c4ddc06908d126de3de84629363193c7b68468935702dc6704225844a3ada113c215044e152a4d4c5371e651b3629886cc9347140c27e8a1089d33c3c274422b87420e0a10bc21704552586170896089d317f48c08a831bda13a2042c085014d24ce83a907302a1086611682188e9714dc3a549318afa24cc2818930844705a4111816a932f154480c854e807300fc01e803917c125fe00d897e93130ebc7304987805200b40138b8290bb00fc42e402b805200ac0138b80803b00748a849858612172a4c0ce5901fd016e1c5805a92ff007c0a848d58a7223524becbcb02ee31524bdc2bb05e525e685e802492df051c012495f808a07ac0374949818203124a2ccc517d205dc635493d998a05cc635483f97fa335c0bb8c7c89f313e441f4935974a02c45bd491b998a345c19b8d149207240c6d0838f1b1d240e1cc838b1b2d23f647e8903016e02c45ba4903971202ac5ec48fd816602ec0568b7891a7068c0e448cd99422f740bc8c6490cb145c43248a982ee2f9a453cc0b02ee3232424cc2910922ee2451c183030a01ba149c551052514d629a8547079922167cb8afa90d309344344875996633a40b98c8c90d33b4419c8335199921965d98c1f02ee305a430c51b0dba01ba1cec047073a01ba42fc1dd19c1217601c8bc081af035c0814857992e05dc60a485382ee324a424c1771839211e0bb8b8685db00fc17644658276119211dc39104750a8e70580830545210e68381d71a2913460f384d0907f314c64c8177179113e627c817502e62ef2151c4310545145e41d851702e62f1241dcc9f0a2e2f6a41ccbe9194605e4635483796fe0f5c5d1472b83be078c67b42b983720de415c468d865639d22e6c083096a17bc7fa41ab8272033c0d5452d896615742a544e58a9215042408bf88573027c2ba82b90b9a1a342968e6a88bb0474212845c875b079c01481211f750d9e0688599075a0fea108c18d09ca01141d484cb04221cac1b343199fb6078216ec26306320b7228bc1750a2d179620185e51e8520b6021804505a520a602281ef00dd158e2b485670ac6228a411cca3196615fc65c481d98b205dc5e746fb863a1bea40ac5d31d611ffe194907a8feb32547c88d5085ff098c18c82fe89831ad435f84c10bee066416f82a48fcb027c52043ff80d60ffa3f0c86510a91c6e103871a8fbf0d341b447dd88f6038407c47d783ee07cc11847d3804e02d432142f7863a0bda3e7c045031a1e123e5c1e71085143613582a4891307c415241c5838a143424447c3864243fc104826d1ea615740d991488ee328dc253474987ee3c22369c3230da51c8e1bc8ef68d9f0fdc12d85a48d031b3c38044c389861eec39182db1039130e18d8749098620fc34087710e461ddc3eb4681863600ac0148f5d04c61a02261c55315f63a4c015802d09850a1618f831b11d5012681f82850cde19640784009801201223dfc00912bd1ede00488d28f6300243fa47a980121eda3d3c00911091b9e00486e6882b002420a45b3801216ca334c0090cd10b6e00482da8f4b00247ac47a1801245e23c7c009232d133e00484ce8f0f00246ed4785801244523c1c0091d351e0600490fc8efb0024748477b80123c7a3bbc00920491dce00490ca84e30024138476f80123a0a3b5c0091cf51d9e0048f24887f002421f47638012375a3b0c0091b591d760048f488eb300247c4475380123b4a3a2c0091aa9083e004820e8e7b002471a473180123a52377c0090ddd1cae0048e388e4b00246f2402580120092037c00900dd1ba62bc83328dbf02241df46d38012257c32646d18bfa23f2367c6cf1c591b167558e488d233c742a7468f80120eac73840078056001a345c5c90d1517663038944856b176415a414d810e05321bec53f06f919d60418de281e3045c078405184da014222dc48508b5197e2f487fe8cab020c76746538106323a326c0831301178e0418fe4854b020c15242ab81060aaa153c083054d173e04185ce8b87121436f404b8106012a2dbc0831df5001e13180068623156c18845838aaa1f7a26bc4211f6513560418de088830c9c8b8441f8a86438a1e5c3f50dd10ee600483af03f23a52078c0d701e10dbe041906085ef18dc6e082631fbe149417f42dd8bba0d62073c2dd05aa039c88d42e38bda))))) (q (q (q (ReplayFast.packedGroup 6 0x75c1b983e307a604a4322852f0cee0804102841103750ad63d68de908461a2415a4671880619c2027c0b1009d291e7168dc32325290629b853f0b391f563ea8d18947f07640f18cfe947329140558bdc81d703ac51f42d383e60b4a124c24919a528d6329801d087d14463eb823105320bea287c5110a1e01ba516c3a5226901de03a807716fd289629b853f0b41286e5fd8cab02f231ea506c26b054d279e2cd8f6c8c2f185c68c49d79ad20ce469349d58342065a423cb8b108e2df222ccbfb18f605dc66a436d88b2105c20c8c3686d70db41b5806d20a9274661f8d6c937b107462649b781063fd24d8c1a30549034e04c80d29347174c7fe85f692fb25f44fe448d866e12342fc49898c5e233215bcf6b056d259e29b853f0b4524ee0008357160a2c4449d8967033d234e13788d28c23174c3084987932226844a940d58a7614cc06a859c92fb00041ab809d015d25e62bc911e92d704f473148d5990e325c26d8c66915336546d384db1a2522164bf801d01c625e243ac3af07561692120c3a70481219617282e711b9218612c825b00dd141628283cc88fb11f4655483b9b262332282c3b50a0920765fe8c7d02f232b2334c66917ae31840bc8c9c8cd319a45e6817718ad19a60ba81731781145e28b881d107516be2d786688d233ae467840978aca1a42007c097001d039e2e480e683a30e2c0e846e7864e1b9a42dcbf3199d02de05b809290af07ac12e4853816a024a28bc1410a2d20de2a9888488bb0e3422e45d98bd2176206bc11701ad1d1618487448f030c9c3c0476b8aba1daa2dbc5d50b6d017e2ae805e83a302dc0e8478f81061e3a3d2c55f0f491dee2a4877a90473304633817717c51f565168d768b530cc441f43158b6a0c5201ac0351a310e861d0837e89d3367c7468d2680b7268c02d4463824a046463843c5996e33c2065cfb51df236ca02dca1b142900ae5128463019604dc01589b700b6057c110405b88c600ac4db80cb026e0884065813708d20e9c4db857d00560ddc4de90cf0456054c83f8f73143a208c03a805a822b033c24f885a819728940658131219e04544db802b019604c479785eb0c42439c89d4115819604c486789b7005613a40658f2f0bd626dc015907b2256188408a837700420b042be8163217e26248bf8d9f078a131e6948d53066a359a1e2c57f13b1032e08a809d136e00ac06584c70afa133427440cb8b520eac4db802b022a131c065857d017e0fec10a83c50fa916a64db802b022a131c1bb857d095616a405f8a4c8fab1f540ae90e119e11f56432841d12f9131e2be89b1098d1cae19a8d52898f0454063813b1f8a127c4db802b06ee15f44de89b7005627b46cf841d08d20e9c6c5857f1a39032e6e780cb095504563958131022a131a395ca250e5626dc01584c708c605a425583f31dc625ac10a8ec118651cae263813b20ee28e2296c85319dd131e51284c6899b0eac3ea44c78afa131c1d589c707f5131e26686e5136e00ac1bb857d137a26dc26384cd138e3b8c43a44e98956118a266c4c7136e00ac1bb857d0456133409890671e5e439c83d82c1130e0b3401c89bd11aa27b408f89d513ad13364db802b06ee15f44de89b7149a131e2be89b11ee641dc4db857d00560ddc4de813b08d20e9c0ca89ed0e2210744f589e709fa362a20fc0b5016e34821ffc5eb06550f965208d0c842b08546614375893e3f0a10ac8a918d1016e48d8a1d146a023c328869f00b61c441f2402b93a200ac0ac8215005604dc08ac469219e0452120c3ab079108564e8906b005604dc4e38ee30afa0ffc0a98469075e26dc4dd8a4d039715f412e407d84823342015c02b017e00ac04e857d039626f42f3857b136e39d44dd8f5f08c612044e8802b00fa17f41ba82150a5a0efc1be8bed00460ca47024375839642344e8802b136e05741d78a0d10d1085e13882aa839727444db906b08c612542488a25149900ae4e88a4f042e27444db857d00560ebc4de8a0d1cea05c418381cb137a179c2bd84b50bfa0f2420f8f1906e9107e1e4855b098e23d4798402b8056072e24884628057274410b81cb005605c41e484630902107c183801d226d107e4db89d120d6085c41f81cb941a04561d383c88057085c4e8906b136e156c23189bb0902125424884e902e20f241e686f9074e11a409e883f0c3a0c1c20f897f099a072c015811510ba23f4481867b114e20dc42b81e709a23384358872a906f2e3465d8ce08e5720dc1f24375875e3c2a10bc463092a27445288481003a42042be83ff20d626dc2fe8a470c3a187c36a89bb138e45fc7718375075e03547af8861211a045412e8171003a085c42e88fd0e5619ec19d89448e5733345c68cd90e5633821bac46313a22944240801d20d626dc2be83ff148e271c77184950c3e05c436f81410bfa29341ba8224948f118c52389d094a3118c24a89d102e20c1c523ca47149f271c7714a47892a26dc52389d0930b18744c24a4d91aa215c4a2857f114d291e835883e86eb2b041ba817715f1291605680b316fd29061588c86947f11bc8904a35816e02f40588b7693b705dc5fe48a7914e33a24e8c9d108c612542488a3520fe04dc4db8469074e276c1e44a3d869a103a51cd0e7079128d64e8809d08c612540b449d593aa094c19d8b991a8608ec65249d593aa) (q (ReplayFast.packedGroup 6 0x23fc13182e71eba43ac14386970a4206647ec91af0b6a422420990a30baa27d22d0c98f12a210444fc4085929602122cfc4b10bc219c4380440984de10222c5c58b0689167647b841111cd164e1e182f28a070b9c2fc42978b260a5c467850311a1164e46588c711910dfe1bf83c48b0f020c883435b8ab20d6a2aac5550a1e16722bfc31f063623622b6c31f120115862a989fe883735e46b7841b1881152e4df8213082225c2204c1a7054909a64a9826914010e7e18d831f11ed0a86204839f216239f4150454393a60b944a3453b9336115c4c7437f9dc61a42182c40507ea17c480b844b06fe041c182453384120f02185d0c90d2104fe16c813f10510006000830a8a0300042c340858002021210dc0010435089e0008226897b00044db44b98002221225bc0012105089600082248433000410c42a380020a8a18cc001063108460008210836b00040da44b580021b42216c001085912ce00087a888ab000422a447d80023cc223ac001217911160008dd88143000405043d3800219321e3c0010cb50a6e000829a8787000483e429d80020a721e0c0010b250e8e0008fda874300047b0439580021d121b9c0011be90d6e0008cbc868b00042a5432d8002172a182c1c50f050a56100830484d3179470e870084ab038c7509017021900262d88008849f00042fe89848477175417485010bed07be09a82991cc50736233883e837b0b94109418b8a7e0ef43b984ee824f06940cb411f8ba617da076c47d19a9039e32287e681ab0e6447040bd80ca0f4a057c5c90b5d02362ff876a810316641b9407f811a28e203dc5bf01cd01a603f83c280b70f04516402d805208ea004c5e104a90006016805b001200041ab87d1102e02bc0aa8e3e80b700b450880090a7614cc0408069092a128424f80ed0b3a016a034c02d00d201ea016c7b712fa002429d8533010200b404087b70012000420b8a4d02c21efc59c831b13210206004800106ae0f1c25188c2805b128424f802d0b3a02f2016c4b50966144c00484a1093e0ebc06a40098fd616f42e28009005a01a4248808081db28445b7406981da0fc403440ed9422011c02280010b7a14ec093866b049e105c58787e0805b002450885bd0a761714299802d0b3a01ec24980818d821b5203dc00106ae0f1c034c0471422062c3e48045096a1f8c3ed8457161d00b6004800106ae0f1c02d8041008e00041ab83c714222afc04087c6801301ec016826900120cb424e85330a76167c3b783f70b7a124431085c5075601a4867863d12be114408f8e0b0da629a2034c5bd0b8e12d425c81370262256c01781cd023d00262a18533096a12dc034886500d2127424885bd00020d5c2e2841d15a604dc86784510ada0022034c49d0922150c2e2847500d102f602d88c080f700b425a84b30a2609a424e88af100d00b613484b5096e0e84016800106ae0f1c134853b0a6601ec57b805b0b3a124c579405b896a12cc02d8a13052e286203dc0bd16c600041ab83c7005a02f45b785330a76150c2e28475101a1684255862b0afa01ec81983eb0d621aac07681bd043a40bc3df833114a106f65ac8001068a0d6c58040ed8002107456740bd805a14ec2998269092616740008357078e1edc034c80d118100b6134853b096614cc25a88af0a26168c2498af3088a09a41d7856103de074c034853b096a12cc2898533115e168c249906d0afa06f452785c5017a00042de846908a222d420e894f02ca002403880ed000200b41f586b10d5e19043248125210e2a92134c269052a125c000841716cd0a561ca80010a7614cc2538295116e0e8c2d08a4d0afe24ec0008417097915fe45b806b108912f656c817702e62aec7728ae0852b000449d8395149a14cc29d82690afa0a542d0800106ae0ec452e807b082e2d845b48b5715fe0d1425e857e94bb40d407b863c852b000425984b5207a0a5449dc41715e10a56000841716360ce419d8b39052a2cb2422c0dd21412036259904113fd19ae000841716d10e5604d826994ba0002093c18b1422011c02184b3096a20344228851052e049a08fc001005a2be45b98b11127601ec08f83950cd609a23b7c0d107561dba14ac1fb052929a61988b4294bb105c5b64a4d949a0002528cb1515d5293e000838907222d5208fc11f024a2b1a526c417083a2b3205ec07b15de02f45724a3f83ea0a92508c05900ae158249bc579126d25861eb8e88908728fc421430b8c020c2c5084085810a152a0e7c1cf198d24de2d28fcf0b4523962f882d890cb32fc1bf45f98ba63ff42fc457f8722469c1f545398a7236720edc1db05d914e62bf8da4889b14e475743c387860d2a117c5c90899086e10d822f0a951d6622480470eb119de33b886512c114be297892291c315fc1f543d186c20f42463c4fd0a06231a3f3c8df05ca2462344c937042519de43289108067157c019464585c20b9c4b445df80ae015417d882c8873178421c45818f761044472452f91e2104447044dd89ba23841728922856b177415a44dd85ce137215ac5df0569137649182e112e5108e172894287c7313c20e8d8887a7215c0fc918086e73db43b141c984d6072215ac5d312d109962e985dd1369082e1318dd0840b099415a87e6837712c42a884fd0baa153c149870d0e161a4c36386bf041613742c091a50bea) (ReplayFast.packedGroup 6 0x5845dd8c13055201fe24a80778832303a038c04305fa009c5f8805500a6015c02c88cd0d2220fc499846f05f2009c5f8805500ae2b0c16184bd05f5012618d807f00e22f74024815521fe02743d5404980e22f74024815317a201dc5bf802717e201145f1807f04fa0a640488bde80ff1aec024c02717e2011c603804517c6010c5e38055002a2eec0248bdf012601fc8628c1509b61c24759831f0ee901fe00b805906d22eec0218bc7008a2f8c0248bdf004e2fc414783171ea501c618b818100e201fc35d817080ff01fc5ef821f067200f203fc07f177601c435d407f808a2f8c0218049178d01c60228be300862f1c0388bbb00fe291405c803d043e01245ef407f84fa010c5e38071177603c432c80290232011c603804517c6005c0ed8c1500fe2f7c7d58093883a300a03fc27d00862f1c0388bbb01e2196433780451ef62f8a038c27d004e2fc40228be305322f7c03f807116fe3dec336864b012501c6021818100e101fe0c08043148a01c60ac88cc804f01140218bc70b5e04b405a802701562eea013c0d716fe009c0968047180e015400b805702062f7403f8071071e0e241c5838d182a300c6058c0f1f56424c5ef84bb01820f2c8684071825a01140218be3178e046c03880db066e2f440ad8bf482072dfc0968045008616bc5f181d9178e046c02a80e502c2054c5fa8bd101b6304c081865d066a00f47398499092a302c60783971fa9035e0af816503622f7205ac19f17be02d4114821f17ea0cd401e40b584fa00540cf8bdf025a011402185af17c607645e3811b008e301c0728b7f004e07445dd80d70502198c5fa821d007a02d43e982ed071230548628c0283a309f435d41b1866e2fd20cfc043050609fc5dd8bf502c2059e0ad88cc825b010c5e38047180e109460784210da903060228be300862f1c02980570b5e03045dd86bb04fa067c336864b10a6031612e803c81830a0c055c44f01ad01c60ec82b10a8900f6062807102ce3314055803d107203040998186815730ac0b380ab198903160b38cc502a630ac055c07108323c9c69240a9818e3f1203ac13720a2419c75082a2807b00f4615812d00e225240728be91a32031484e8fe7018e3e346908b911a2a048403a8ca31cce0b34421808f20e2349203ac071129203145f480c7172201d4325909a80eb00f46158d1900e242747c68d15024203140968fe71a4202a44a480e50052195c2689063139e34a467b827d13b2132c82b403d80ea345459080dd025a34640f085fb1bfe057c15182cd1722349467f8843025200f40d8408f8156009c04741b1804e04b403880c51fce02a40608d2117d2023e756909a80eb037484f8d1880e30eb4219807518d61064615907f083230ac229807080eb0eb40d88443185601d420f85bc80eb06c427f83d11a4a110c61584171a3a34841cb81331946172c68f815f1722009c03a81d1011e2fa432586510082030435e90cd0d3e11740e983eb0a0e38f469445cb87a234942218c2b082e34740388f188b7b057c5c844ff82a630ac221c419086734941e8c4951a4d06c624c8d2680e3349420b8d1d1a4a2c840b38cc5026601c463580dd0bf637fc70584bd02c210f420384a51a320e943be909f06d206c4286407182ce33140a98ca30266108407d811d01b620e46938d1909060f444a59091017e00640388b9101f2107c27f808f065e192c157866087a312641d6c1671989064615f8eca82cf059c0c089451dda24f20c4c4331e31059e69381671a4a064421e844303122c842fd84bd1c1506460b38d2520fe062620c8c2a82cf349c835905f194600640ba80a717d1048e6a58b9717de07446a240738fd600e60b38209064a050c72786e30352027401c914301f241641e483f11ed900e619282090dc6059c0c882790036393c732818d0352062401181f1013a06140c1815311461e1c1e48fab00720974315896c807306140c1832504121b8c72781f1013a0f241ce8241070e0f442be896d205a21dc24d82af0b7a00e403980ab083224d2039c07302460fac3588419172a2eac1d68ba0824700a45d38ba5173e2e3c091905a80e701cc84d8f690c9610646a48d8d075a366a01cc039181a2fbc5be8c111812048c0f389aa87a3061419282090dc63d3472743618af209720b3c167028709ec0a1895682cf027419282091f3e1dec71286e31c9e07c42af83611b6a255c13986e902cd0d8604e832504123e7c3bd8e250dc6393c0f8855f0286051c0b380250b1a0f420b3c77b1eda097407c80cd0192059c1b0896e8b8f0fdc6f945c5808623322decc47170a31240e88bb88b63120c25445af97c60ac45e345a38746385a1e6c3c9079a132c8b645a1a25e3df47b545698756258a270c0431d89104e2bc87a487b70f6c35684e085ef0c6c2a742939d9a0f4a123c2470f920b6c4f74287863a18fc17b87051b89091e4c7888f0b42091c4f989f90aa60c6c302860b0e1a27ec36385eb1b6e27dc4f787b913e1091e2d0888f131e27e41438247109e23fa123c98f06360b1427b824713ea14244fb85690525091e1628f29075213dc135898f06361f242b7829313ee1de412382f110c10a1e4c785a113f2223c126825113ee0a1c27b850913ea175420982df05ce350447f441386361f242fb86f71b820bdc50588ff04be091a143c31b058a))) (q (q (ReplayFast.packedGroup 6 0x7f602a804700821c442408e7302ed067e02b804f00b21b7449b8055033e289c73987ed02ef01040238f05004e010c453817707ae321a0cfc19f0fd9070602a804300ae0abc172810105f231ca0cfc04f03fa067c2ab86d91056011c02087110c3a1b7402c80570a3213dc02a8045008607043c8809d079a0c9c17d82d904be167c41041c18082009c02a804700ae0abc17c81c083fb010401387e9013e1ce20e0c2e504ad06c60bc88d4833f010401382d70f8d000e027819f1c9a1c6438b87150d7e07f4117821d0ba61b242b8804f0082009c02380450086015c02c827f047e13dc28c85f5036215dc171800307ae0e5c5ae8d0d07ca07643ca871f0aa60702001c047008a010c6c78c8d1a1e1094001423f8ae201040138047008a240c27884c3108212bc2a987cb0382363c68783d905ea08fc3a641c18082009c0238045006e010c05883d707aa321c68683e505ea046c11f81c084ff1a4c0278041004e015c02c84d90a3209fc0278041004e027c3a3427f89f61bc41eb8da0845f393438e86390ae201040138055008e015c12b822f04fe21540d882f884ff01040138047008a010c02b805909b214642d288d5049a453a117c041004e015402380450086268c27b85a509e20934696860f06860aec18d822f02ee2352117c7bb115a20820fec04f200207f442a822f05be0b9417387971a821dd2117c5710082009c02a80471346095c27b85a5058a398a0fec1fd043b08bc3aa41fd9c9a1c5c35f804f0082009c02a804700ae07f427b82c505f6095c10e82e70e4d095e6a683d71a8d07f602785db0082009c02185f70d023e1c2fa81fd05be0f5c2298c8d056208bc02280430e7208344728728845f013c10ec041013e009a0cfc7fb1ed6174c38c87170d921a4c35f819f0fe240043f9821d0bee0b7c39a8cf50f163ac46a08764843b40043f987ef008e011427b88a90ff6015402c87ed08fe1fa423484571a21067e2e98047008a067c27b84fb09e21fca0cfc5531951013e0cf804f0c5d08161398c5e809f067c027821d00aa014c0c384850082184c30d85fd008608bc41684f9029603fc40287b5040a1e4a10ec04f033e186c10e422f80aa015c17c82fb070212f210ec05500a6061c00980110082010c27c815104120044009805500a6061c020804309f205447a885df00ae015417d80410086137437f420d808e010c2e0822e83b709348cf41cf813a14120cfc04f03b6091424d819f041a1fa423f81ce841b067c1688421009e0914303848e833f091402781db0936067c0e7847f1e361f220e7c20d1c86181c00980110082010c0e78151066213e20e7c325039e1f0c13685b71035073e02a80410086015c17d8769063e0b9c0e7420d905611fc407419f9c861c5431b8dc106f20834415819f0282052c6dd87c4841b0de472187170d7220ca0edc1db041a091402380450fe606c427884f70ff61e2c7238f7d21bd08360ed827f0fe5076e02781db043a1ef442a885905961c6436482570c5a08343ba82c5064e21042a98ee10fb5083616587170d7e174c1068db284af0b2c38b86bf0ba613dc10685f4843b011c022821d04ae13dc13f81b10aee142427a85c10ba209142b882cb13461c5c38a82e705ca18dc3ca875b15f6154c18b84c084ff1b7431642578dba011c02284f10c59087636e862d036215dc3d182e30202203a0edc04f0926011c022809b043a06c4278857709ee142417184f50ba2076c12285710c121c6438b86c90d721afc12b884b0aa631e212bd0df113a1e3210ec1db10aa083622b880908fe20820edc0470082010c6448bc307ae320a027c04f0f7a1fbc02786dd008e010440b88310b8620141bc8c050337027c3a1404f8fd6013c0cd882f0082011c02181db09421124852880108ae20aa0edc0410086004c008820d0a2e0af40a88bfb060e216c25384531056174c246419b833609120e8c047008613843438405201a1ecc22887e3134217c43c4419b8082010c0cd84a10a2e05040a585270f65066e0238041002e016425390a5082e10640cd8d7506d20d940af855b11e9013e020804700aa00dc02c87fd0e421fbc3f681d10fd21fec23484570b4236646068d9105d20bac1c5804e83a340343e341b1808e01142bb90d6833f011c02080430cd103162be805300ae0944062419d82da25940b8416785ca0b8405c4165a2d23ca205ec0bd04b9038e240847908ee14fc2df8ffa81b715e4222403381c60a1418d831f0ebe0c5c06d8032825b0ffc7254033806604b410387a0825b027478d83f31b963d3481141038ae2027c1ed40e3863e0c6c476831f063624b44318e4d01c61c641cf86c70aa239dc79b88ea81c70a1406dcc750339035e2fd816e8173035c47c831b0172250407f8923012e084c63a8906817303fc49180b909022454887837712320e144888e57127100ce78d910d074a02747de84e7062200ca06bc77f00e6241a05cc0b9120d03060a08526817303fc12286070c5a0fc478d8922816b337c6008177190102ae16782a320fd024e66b89e5195902462d1843b1e5d01fe12b860480ef0bcc69c407181c63caa024c4ad09560dcc8464027808601245fa802700e2059c5dd4071804e01c40248bf50086233441f83070f6601da013c02717e2014c6ef804917ea05845dd807f182501c60248bf500e2) (ReplayFast.packedGroup 6 0x2fc5fa40dd8256037421e8b3f0216038615e8e0a804334cc59f81d903c6079c6848d17004235aa03fc07f06de07c459f80e11fe501fe11f835706b9014e0f8805280433eac010821080f317bc13b832c80130ae408083790011001e57d87051b9a464c38586bf0e1a1b242a9807f040215bc27d823b060620dc1c98079068e001a1a1c32521f5070e0e1819686530ccc7004311829e0f1c0b5421d8d7e1a92065c88311020c1443f88890196181c240824506ee1eec43d887d1e0226bc44340cb91120c1443f84570806175c44580cb06623dac6bd8d7d0e2e271c24a86b9014a0bac4ed842a819721ec440821d11020c44445888910c60b9c182887f0bae1204201824508ae44bc1bb80cb0dea1eec44384b10f72191c2f5886e86230c1443f888910c60c1e17385a0851b1064146430590f6220c806888085eb070c4ea42eda28a30a2175c33119ad0ba6103914685c70afc28642db926202e214bc57d04a20a5a10ac21518660cd442d42d9a2ca05b216bc4970d890b4e0f482d285a309cc1d082d9031a0152165c2ef035a143215ec5f10979083e51b84ac835711340d5881e807315e41ad4003841e000c01c4073800601ca15dc0030aa90ac600183048357000c0d5408180060202154c0030a1d0a8e0018a34853f000c25c428f80062182057c003015d0a0e00191248503000c21f42178006085a13fc003114509c6001829e829b000c0a64031800600c212bc0030d1d08fe00183b881b3000c06c423d80061ec2117c0030f41087e00184b2843b000c3d3420f80061b9a106c00314c90816001841483fb000c2d941d58006160a0e8c00305b5073e001878e8383000c26741bb80061e1a0d9c003088106c60018784833f000c3c1419b80061e020bbc0030eed04b60018270811b000c046410380061d9a062c0030ec5030600187608163000c3ae406f80061d4a02cc0030729015e001820e80ab000c39e405380061cc2027c0030ddd011e0018df0804b000c0124043800601ba020c0030f4900de00184128027159c0dd40118af20d12001c04f0026004400180531002408401b4003802600440018041008601540cf80410006004c00880470086112424f851680ab127424b84e0809f004c00880030082010c02780110082010c28b80130006127c25180470086368c3428d9480a7004c0088003092e066a027c497033d004e00880130c0e010402182a91311009e17c8868802f275c67840118022005c0a58816802f005c00887b4802f030400940118022009c00180410086005c270849f008b127434840178282004c400814b002d00de00987cd03a2091a013c02702961fb40098e2d0e321b1c01b800307c2148c3e683f1104e39dc3a040378026000c1f081030e81009e00880030082010c01b8459109a009a01bc0130c0e0cc2013c047008635c463d84251af10046008814b0006126424b80130c0e010402185a8802f149c3d7401180aa014c02b8059126600dc00184970932180402980450022005c020804300b20fec1df8027104614cc01e823d0e8100de00184970932015c02a805900a624cc020804307e200dc191807d0c06209c001801307c2159474e87190d8e3cd42c240378026181c001848f0922083424b849900aa0114020804300ae0bec47284dd0cf5004e0098245006e18bc00940378026091402780158c561faa009c177002a004c01b805300ae097400180591c9e0fea01bc013006e0c5c193800307c21b7402380450082010c05885510ac6009c06287270e9a1cb413189971e2613dc0d84037802604b418d8036825b04b42408d68825b209c0628740802706cc00984810f72052c0964013836615e400183f10026004400b83bf06b605420d9c57900060fc400880170366038c1df835a836706cc0968e5e8367000c0cdc4990335067e24c88cc833701042e241778082009c0cd87ee809f000c029805907f900560e087fc8007013c0018015016203143994015802a05dc78d882e82ef05dc02c855f039d05de78d804f000602c404b8317063e10340d9876881631fdc0208027013e1d4200ac003009e02c400a87ee8163013c00180b0802b0054058c19f016205da00ac0130022005400b86a903aa00ac2e187ec83ab1b743f98017002a004400986a90ff613f402b80590a36011c02281d50fd2120c45441d5808e01140218d971f96109446a419f808e010438840b183aa1b7405888510ea206e40098011002a005c0cf86a8816303140ea80b10dba1d3402a805700b2146c3aa82f91db10756058879f018a1ca2058c5eb0652081201bc72d018a1f02001c1fd000615f402780470082010c0138c7d1aee35cc1c58037043a310a01bc03704fa000c0278d77008e35cc1c58041004e02c40218c7d03fa15f407886590d660fa201bc003009e35dc0238d730716010401380b1008a342c0218c7d03fa15f401b86bb188600a408b83e712c21abc0eb81d50c9200f467d909b043e2e7210ec0b107ce1abc3248179213632b40ac8b9c83fb000c02780470082009c6bb83d71ae505de020802700aa014c023804300ae01640bb8187090224cc48d83d7190e05e4658419f8082009c02380451a1a0f5c68740038006067c3fe804f03830104013809f0ead067e027819f0b86015c02c86dd126e07f43f487fb03821e2c2f587b90fdd)) (q (ReplayFast.packedGroup 6 0x12a424780c110e100de00a826d006e0fd413f813502560c4c40f81ab147d00de0678fe71bbe061a00ac011002a125c3174015802a166c02b80370ca641fc7558214806f166c87d80150fd60fc41fa80750b36162414c8037226a0d6a01bcd1b06da0ce417640158022128c31740118802005400880b1006e01d4691861d095227f2058c0110bd609b41d9815321fd0046300808304da0cb405880c10816397c89f814d0b2211cc00840b180ae020c01b860104da0cb42bc8ecd06b5015e1368083018612d42f480b10af2015c85d826d01060d6c02a81a709be4412061c0c304da0824189810f0c020af40c88197034606320cbc19f0fd5064630082bd04da0c4c70082e3032e06360a3806e8257054c33a81f3054d043e104806300d609b404186011c020c4c095818d0666043c2f882e30ca60b440ac83c10a290636136806b00c604ac0c88328825709b41898e011a7e04ac329418781ee194a03ac26d00ea0a9c09e82ab03e608f203ac137047a09b409b818700ea15a440f81fb147d01d609b83ab00ea06bc234407584da0c4c3008e0100ea054c0c68065026e061c1d58333021e0644235849d10d106be513846c8323043c472418d83da07a4152418784ae04d60fb8488821f0bbc1788042818f0b141388f2880fb1f9446b403f8abe141200bc209031a0c4c87f807d12f600fc00b8343009b026c3194017831a0824189801721fe09cc0c8803e802f06347278017030644fc4fe401784120634189827304f6043c34590ff04f2005c04a80251c9e172489f80c7030e128c026813506d606bc1af827e826b0d54512809a809b061c27b81f504fe01342858134821f063487f8209062609cc0c8801704f209ec04a802500fa18041a782190dd2043c30c862c832304e4384410f9c9e005c0638209031a0c4c139807d0c0209e413d8095004a0d3c10c86e91bf616ec87f8349045a0644847810f213a12944dd837b03c9064628e84e3204d06360aa801680fb005c0aa8f76807f00840eb803c802f005c0c68653041200fc2e0831303221454316807c831b06340c882090a2a005c5198929046218b401e8021066a30d420e836b1a85075e19a8d50831b064410485150c5a005c01f85c1062601f60a98868807f005c0c8823104121454366892903ae00fc03e82ad04c2144c31681df003101f61e98231034e43fc0eb8191041214540ee403f8412145436689290462180427b807d04c213b4156818d010643fc1e983c706a200fa03ec1d70322082428a8929046201f40f190ff034e0f4c0eec0f702a6051c03787eb0c5a088203ec1910412145403e41d78412145449482310d9a005c32982ad04c2144c0c881d70c5a077c01041d7846224a436682090a2a005c32982ad04c206440f1807d863e18b40104017841224a41188d63061a1f5c0c885150d9a18b403e81d705863c8c00b41d78412358c18687d704c20afc0eb407d8322082428a862d125208c46b18313061a1f5c519860103ba01f47918139057e0bec14d81e71f5a368c20b8d8883cf08c40d38191041214543168a3312522134289814700de065445484e9143101f603e817083bb0b0c0ebd0971e4612a43f541918412145436689291dd606440eb85c10c2a179c18981dd03ce1f5c79141e782a6194c28981e5898e008418f81e385b61a220efc72b0079077610481d70d9a064477585c1062617a4233861503ba45041bf41dd83ae1b340c8861510d107663eb82f883af082436685150c421ef4319419d80e217ec0b8419184ce39020c4d13b041900462fe801082eb0f0c19940018296123c68280011d9a093a0b9c559047104d6123826913c10466198814b1199045e20c8a42821745fc1b283a5094903c6147890c81bb09443b640d58c561b62062c1f90c7609fc04e83a91de902ce4bc848e815b020c1e18a0c81530c6c44a407f840e0bd2020c04100e501f609a8510807f051c012403b847e0314252402d9a7a35ec2f98d7e80530f0442b4021800a359400c8174800b00b466880ad000a31dc00c8c3b022e00a401d807d02e6329c6ac80211dca358401e803f00fe0cec32086431a661ac432c80f104fa425406a8d6a80ff00b4668800518ee05cc65380211ac235a41c583911abe06246ae403f83ae078c0ee8d091a66064467c402d8fd612546b44021800a432403e40198042054c653800518ee05e400c4021800a31dc6688021005a35940028c7719a2046401d80df02b22e6c059807d21923b946b0803d072e0cec6998fd110be33e2016ccd1000a31dc010802d1aba0e9c6b487eb026e0564365819d08d235a406f8005086a11fc1e98f0300f900b6668800518ee00b46b487eb092235841c88cd1015a001463b811900762cfc5cd816d033a020c03e8ee5007a0cec6998291009235ac0f28ce0805b0564010c173194d00667b98bf4800b35a400c80dd1a66042c653823b092a10dc002905f1876048476f8d5f007e41a46b08021005a02a45cd40219a6607640f181e703be00846848d171ad633e403f8d5c805b00b42328d5c81c341fc07085fa821700648358153021505d620c8c3a8033334411d906b194e0374699817520be2fd400c8e6504230cec01e40dd81ba084211dc0dd20fe042a108cf911ab1008669981df004233e206ec0dd086e042e61d84191ac902b605980ad1736) (ReplayFast.packedGroup 6 0x394a027c9d1082e106461e4015817e364c366400784ea01fa002c007000a1ef424183770bd21ffc0c181e6800f1ef419580051ee6120c1bb8b31144e17a42528a09059a0b2402780150c9e001c0af86cc802b1ef419585e909060ddc00284a514120b0416480cf1ee62cc429f85410a62289c2fe83fb0116014c00a840701c1022e0aa80cd0d9900560c1805302be382c04587d9002a0302029c09d02dd013e2f484830f7a0ddc2528a09019e2cc429f85410a62289c0b0815702c6022c003877d07f60f3c703844700de049c3ef40078f7a12941d28116800b001c513804f0f7a245402989bf06360012029c007009e1ef42418a2721ee03f4029815f01860bcc0de8d5080a71ef40038b31144e014c066c0cd0015014e0038483002d013e3de849f166214fc10181e9062e1ef422f8b310a8207b4195831f06360c14128803d009e014c28688ea83db0c5c48a90f703da054c18483b30ad907b618b831304da15b20f4c7bd000a001e19287bd122a289c0f489bf1176060451387bd122a07a4109849f1ee6120c1bb8317146229d441287111d32001c70389211e5229ba0f4c7bd122a07b418b8181117a07a41a041ed8f7a2cc40b183750f7a3dcc072848306ee0c5c0c0854f0e1e18e41a080cb0e5e2234009889683d31a8c31b854e83cf0a84252416d862e040a0a2c2630e2e1c54376863714a5036e01b840301b6175c084c263063a374c08441398c4e189429f8bae8213098c18e8fdf037e1c1429590da81b71fac01b840301b61ef4084848106ee1eb42018421130612c42f081bf0aa225644d78212821316b44b940db806e098c18e84030b5a13ac4c540378172051405c80370822237409c81090f7a079c0b688df01b614bc3dc84810bce16041158e5681b702e409c81090f7a05b401b841111be115c06d41e7817205b401b841111be115c09c810911ce00ac47187bd01b7368c240852e806f02e40a280db11ee02e409c810902da00ac477845711b21ef426b80370a5d036e47980b9027204243de852f01b623aa09cc0b9027223640b6880b11dd05b6297805b0fd504e605c89a106360fbc2ce87eb0a5e31d446d410991f610444744049885a0bbc506850d20fe0b4c024822f21d903ae2f587b881b7139406d407582da05c4075807481e33aac7b984ac818f031c1798d3d02ce15fa063c0c70c9e0e0c70682c501e1031e01e83170c2e0cd466b8d3d02723f341c180f12282031a078c5131a1635fc6b984db07b9034e02d847f1c0606743438033221e10142f8900d0bfe079c069844708960ac484480e1094e055c1b640d380b6075c2e78e130a9214dc23f81b1003e380c0ce846108be44b407884a1093a04240b880bf051e034a084c15d03520a3c3a540f188be1184709853f08fe042407841e780b640340ce868708fe380c0198e1303ae06c402685cf0042055c0ae81a9095212ac266874a8213016c709910f03ae00ec2e784c902120ac20f2c14712ad078e1d1912a83bf162c11b40598106348c02c90fe838b20fc7768a1e838715f402641a38122068c895419f826e433a09dc5eb0a95045e08b89bd1b0d04261de85490b76016c230819f038a439418a81090386009201dc4ab094a259c520813b00750196036806507f5077609b820e83af403c23f81a38136068a038c07119ba106461241c19b6218320d0c32700410676216805a8293406c256412d86f2027c5fb4037825a120401b40d78b7e298a04dc5c904ea03a40fe400b9e9a002a044c19d01ad01c620b841d184d016e02d847f0d0e1c0c43c405b80e2128c24e8e1308fe443c0eb87bd0d0e0cbc02d85fb083501c623f808900e2129c8288e0280e311fc0388e02811302240d0809b122a05220d0c089144e0526343832e8113052423f8e13201e443c0448153034207040ab847f0a920a046ab81dd1f0a0c3401941dd88be09fa0e0d00f08fe054c34381b102ae234c0198d5683433c8c17981f302ae085a0a4c47f0bfe384c29b853f010a1162096c47f03be04b425587bd1349034e11980d30342010a096c47f0382443c80781490d0e15f40a9815703ba12840028033025a0eca0eec45b0c5a07720efc1c10afa11fc80681df030a127c6fd844883bf384c734847f0382443c02281d683bb11fc8878405124e112485884a483b30b942fc41d788fe101449384492162129a0e0c57d08fe4034807807120a21dc473341af8a26179c13041ab9c9a28c20d1c5f108a9065e18d879a831b34c430d8d2a83130274179832718de07620c3c26f220a069c15281ed0b0d053619382cb026b31bc2af809d037604ae1748282821f05dc49040d98646054c061c26d076501a6034821a8183178c0e040b188620af203ac0df0539015e04f89a680ab261c502404984de26c201bc02b095100060008036802b010c06c8a3e8003000443a826d002216940418601002a0a9c09e804921a1005609b90d1026e11a41b984aa80031fac779814704da00dc3008083002212ac1b980151de6037c000802300aa03042074055806e09b43008083002212ac1b98ef3041238041278103091d000613682091c021804041837301be009400083bb00aa093c247400184da004409a860101060dcc0308137138e010c0c48ebd0b7e15640004037802225da00ac26d21f20aaa008c015006e004402b80750fd6)))) (q (q (q (ReplayFast.packedGroup 6 0x9c026831b0016023418b87eb018605dc04e8f1b221a0cc463781bb06ae032c3eb82cb01ba150c69e40278636002c04689df042615443f5819d04ca389c38c86c701863c6c1f0809480171fac18d80c30016023418d83170abe0274174822f137e157c04e82e9045e009a005c08d062e0c6c061855f013a0ba400583e10bfa020c040800903661ef42ec8283005603d4252816f0c3a0f1a040c31b0186002c1f08f1b1371002e18d80c3011a154418b80cb04a239dc37086b5001602742af8177007a20644d487bd03320f3c4f189c48017157c04e82e902ee15f43278f6d0a0a3ee40dd8081045e06cc2ec81eb2302267c00589ac812b39dc065408d86360c7c06740278f7a15e42ac809d07e20354533892b05b208fc062400d804e26d405e80b9001a009c4da809514c202e4072808d14ae2bec3828daf1b9a02a2046c247004e26d404a8a6104c603941ac85db14b615dc0468a4a817b025453080e5004e26d4459860b0aa602f204ac0950f7a1faa072c027063626d204ac027136a22cc18d8021012a0abc3468a5b05660c9c073409581fe22cc04a8141004e26d418d91930d3a1c3c072896901d6292a072c027136a0bdc10940e38f7a038a05eca5702ee091a04ac0950f7a03fa006c8b3001a084a04aca4b01c603fa047c14b0dad009e01384011495009e0398246802f04d4123400b8f763c044e040098f7a197c00485791142121c01386e51dda3dcc50f400980161ef473a865f012a005c0048a49117629d407e8379013e121c05e8f73011d02f605e822b029102f66038ce50dca3bb450b40958016005c518408f8a62023c37c8a02811f292445d8a31025a29d2025c9bf04c6248201ac22902d1002e3de865f005603c40058093107e1ef432f856b1ece3db401a400b8f7a023c24381850096055c005404b830606143de865f0056023c83d8499090e150429885eb01e217f440e831903c2007c04a80bd009608ca05ec0830b7602f204ac7bd0cbe00ac078881d03c2007c2fe808f0bd60c6404185bb0306061483d8499090e058c04a80bd8c9e257c73182d4812b1ef42a08531046a012e02587d4811f1ef432f802b01e2009c31181330202055c0c2800b82aa002c36640278f7a197c0808133002e17040ab8153076613742a640178f7a120409c4015a35a065400a802b0f7a000c1928017004e12b200bc7bd032a0c94010831f002a050c089802b024e005c07880e50dfa061424c8165012a00f41288253017a08c44948ecb04c206bc14b8a2f0a7228740478c14817b055487f8866812b1ef400b818502ca12640ca832500420c7c00a81430226000c104802b01e21bf42fe864f017a3834863825d03a607c4028811d02be0254113834b022d047605c80e50472063c2ae82db192e30546d2808f9b4204740474165864a14c430f8db502aa002c75f4017832a005401587bd002e12a200ac7bd107a2cc432f8483000a00540b24009949222ec518800914e9065637e80658006280a013ca3700ca20d4013401780060c9400b8835094905963de80050b6100560a183251c2e005434841278bd217ac3f587bd024e18740b284a91e5e12ac18583c482cb049c0b285eb0c3a1fac3de86fd01b20bcc26e8d5082cb17044ab4133839a024a093c5c11ec904060498f75103903861918000819f00cc47840cd85ce3542061c99b018626744c880cf1286040421682471caa1c5431b871704d603344cc80e1132a2bec18b85b711261eea070c991019e250c080842d048e03344cc80e105890406061899d132223ac4c980d3048e0c1c4cd40e189ee14243dd80c3133a390c1fc8716819b030c4ce80cd048e17742b285510b4e038414280c3133a05944ca830f133503864c680cd048e26442ff80cf128603842e686b713350386061899d019a091c2ee85650aa20382066c0c3133a264c4c88e13056e1c5431b80cd0a9d038614285a6819f264c061899d131a15c44cd81d9055e14ec02d8990801306e42b780088187264c4cd80c3048e033c4cc80e1020226342bd86b682031ef47fd899081c3030c06789991336091c2f387bb1e022632067c7bd1336030c1238579019e16d42f5894308460404070861d0fe903862fe86271a7a06d463e40cf8f722642061c991018642a2066c3b7033a0a12061c7eb0a7e1ef4240862707fe3fea045c1d700b5018671b803f13860c6c04581a1124900fe04589250646030c45f806114fa09443e182cb0c6200f4327825d1c1e034401f8a0680c3022c492832304da004487f81430ab238dc030867502aa069c1418a068187022c0be89248117022c192831f018301fc12280208117270c0458201117d022e4e1808b03320bfc34b86831bd629fa045c9c305fe1a746e6870f0d423ed453e808b0a92281c10183f10fd5022e18f8a07013a29fc0ed84be80c30084000831b1385006600c81851b9d00660af816102a63f1404584a101c61254030849f079204cc23481950032033406080c2819b00ac24a85eb03fe280a061cfcd1aa10306250849f092a0cd401e8d930e222782045c08b00c23f14250849f092a05840a980f50792006412380c301820b7c18d90ff0b42266a061c31b21fe2672060c31b21fe26440e7819a811705847e2849f0266022c07c806102860f24142408b9f8a128400c407f8c5e0082029cd7d0942) (ReplayFast.packedGroup 6 0xd9408b40ff89020cc2073c4ad212a04f473180c681b700041f740c5968e456a026c4dd01fe0314093804d00962602062c16701fe00dc173894d01b6039c2f484850656031207fc0ff05ce00dc0b3807311b503fe26e91270cee03fc05c805b01ce0ad42018e2d028a0b8417381d11299013607e80278afa013200ac027002903860708014806300c400a40eb81d600520efc1df002900ee01d801483bb15f40ee4011802200520b9c173002902ce059801483cb30b400a41db9dea00520ecc6790029075e63a801483ab224c00a41d38b8e00520e7c2bb002907361588014838f394400a41bd8a0200520ddc515002906e65208014836b0aa400a41b3944a00520d7c90d002906ae1478014834321d400a419ba23e00520cac74900290646367801480bf017c00a418f92da00520c5ca670029062631d801482ff289c00a417d935e00520bdc95d002905be4aa801482db0dc400a416583aa00520a6d01d0029052687d801482771bcc00a41398782005209acb03002904ce2628014825b400400a412b9cbe0052094cdf7002904762cc8014822b165c00a410f8b2a0052084c58f002904062c6801481fb15e400a40f58ab20052072c5570029037612d801481af0fc400a40d587ee0052068c2590029033e1fa8014818f169400a4027804e299a026c04d015f0c9401f40418642010204dc4710dbd01fe04d80ae80cb1ef429e40578f7a3112025c7bd1ff500a638b87150dda18dc29086048047000403f4015809600a40118015019e248416e8065137d00a60638a49004707440148023019500a60148015019e008c00082dd1caa1c5431b8afb10d622640bb88c88053008c06388b080470054067802300521fe438a8dc10c6e015c0688f5d121e000457d81771475034602b8015019e008c01487f90e3219f41008573018e027c12581b705fa0cc431a852701fa050403d86a680af0054067802300521fe438a8dc11eba2414025c3270002013401040298046005406780c70736154c1238a5502ee0a1c48b4023805200543f5802303a23c6c4d3833105ad00a60e880150046015c1988bfd1d563c6a011c1d11331005606387eb0f7a00540688029137e08bc071848100460ddc1c287bb134e0de477680cb00ae3012014c0d10fd61ef40638029117608bc240802306ee0e144678e57114900a63f587bd007e1fac014814101c6005409d8a310aea027c10080d1001217f40638327065624840258f5d0d321a5c33e874f049629d40db857b21ae0df45018f190436442a014c0d108061fac3de80291462027c2ba800123261a6434d869d0d5a199c387817f0c0a00842908523064e0f7c4908427041500a606887eb0f7a031c11784810046006c1bb8385014e00a44f48723143100a63f587bd045e139462285fd14c617241db80231e3602741f987d903521c6c01486c281a31fac00a87bd018e29244d9822f01c61204011814106ee31144588a59145215bc100809f048e0edc53180390b92034434c867d049606dc04e871b0fb1034614a81b3122d033e53e81d1019e1fac00082450341033e49f80c714be033c2eb8212819f031c52f840302122772063c7eb018e033c068900d1441034606780c714f9033e00087eb01a6033c38a8dc10c6e181457d80651406149453789bf05fe043a067c0d30355019603287ea818f1fac3de8213166214fc2418005095200242fe80151c220cac06382e7124202c4064c6911dda0f12063c0c91dda031c34840c9878a031e1608d50818b002431440bd8ba6177400640ab91e2219c489890b148e2492054c0ab0bf502567748d72811b00040d04089883235ea042c125025233aa040c83f20d6024a002c005001101be2f784ec80a70744030403f8002008201cc7bd01ae3fea013c0c52039005e70389cb04a9002e2a4801f004636ac264818a800714fc2a485f108a2112c22f8ec9038e16aa000c00b0002000c013856d0016009c000826d03ca0c5c00b81870f86000c01c803f00de0f4c2f68a0513c227fc50085b71c9900fe00580270002000c00b8039056a183438b8953140a087412340178072181c00581430002000c013831704e61b5c0f28141007e0b2c0208891002e278450285dd0b420cdc0bd40418412180415e8191034e01ba01fc0270002002c001856c8073002c18b80391dd6009c01f800a8073009c005803f0002002c00180270c020c7c09380150f7a15e451385590072021414982f309ba242c78888668003000401389fc8003002c18b805304da08242af814300821b8c0f28dcb0a7e06b40d380250002049c1b083d3069a0322000c2090dc606b4020853f1b9618bc0be86551ce6000412e80d10405014e039800a8063096c747402782da002e3f580270016023418d83170102020c061809d18de06243eb814d006203d42a3914302de0f1c16185f1091e014a040c08d062e178c18d8081012a009c046831b062e02a404480c3001f05dc2af809d001e0b62054c00b007a0cd41988d3c81130c6c0058095011a030c18b85e302ee157c04e81b3026a053400782e9011206b40f581f9065e0a0c7f884ef093204543ac80c6812b023418b85e306360134040c0c30ab202741f8812a804f009c18d87eb18ea030a013c00b011a0c6c18b8027009a0204061855f013a3c6c17481b113921244462889a8103)) (q (ReplayFast.packedGroup 6 0xcc00580ad065d002e0448c42800f000c24d84950016001c08b800b04fe000c23f8673092a126c240907f02c2040c010801700660124197400b8006125424d800b002600640b081168027019c035806d00261c940058003092a126c23f84810802006c1988017812a091a009c00b00d6000c24a8499093611fc24083b1002e020c200801d1ee6004a00ec5ff03c2414c855811100f236a200bc00b0006125424d847f002e006e83f81168033074405440178006126c24a800b002e01ac0338ec70fba045a00bc0030936120440e80110661002e001800b06be0ea400284950932126c00b810300424554019401780da019c0b081cb13da00f420c8538800b004400240078f3244d423d4005800a001c0018499093611fc2408185030606d406381b91b260cc4856881c80270cc440e4007800e000c24d8161007d001e0028007001734bc7d6847a800f000c24a849b022d00160ab8003093600fa001c5ff000606c40c28183221e006c00f801303a20064002805b033a10142f8821f1c26380c01980f9000e173c29b8157001606d400b84d3034a09fc22f836c8033004c00181e502aa4082002c0030362004c002826f064e03d40d384d505d1001600181b1003e07840e8800500364244019801902ae0cc450d40198662355a009c1d1038635f41988005800606c400a86fd000a1ef4071802b003a015c0aa802105d200ca001c00303860062003c08b1c2606c420280d500b5000e00c80131c261524045910f0362016c20285cf0006041c01384a708be001c02181a9035602640ec402780b612740e64019802612a470981b100b6022c2e784050006403c00f807f0bfe00c46be4013802606c400d8019058e116428b814b004e12a43de8330804f06c400d8019058e004c022401989561ef40d8801b0026029c28b80e708b1004e00981b1003e44ac25487bd03a20cc2009d07f0362007c0868113225604bc25384a90036018c051806b221e279c009807b0f3a0d94027401381da1c1c3e78193039200cc6ab815d03b21b0c86040098fd600543de803f007200642a88001004e181438686c70026120c0048377019646843dd401380021fac00a85510f7a00fc19386050e1e18e438686c7004e00e400c802b0082060425683e11cee004c065404186820cfc173886680730054032801d011600aa00ec7bd01c612040ab84a88027002400c80130fd600ac3de80f1003a1994455401d8aa2175c22b840316d6303c0df809f011a219a004c0090027199444f400980321fac2fe87bd0012176400284830af612a406480410cca219c45c873f0e760c740094019804e1cdc4e04015802200740c2817f002a00640a9815f20fe060c3de803901fa00bc1238a0508ae1ef4042402f81ae073c0bd40158012012c30e801d030617f40bf8185092a03f43de8499039e00e401785cf096e00546c980f502da11f402c841d082e2edc60d8179184500be00e80fd009603d4094401d80960074017816b02d202fc004817f0f7a00e407e85fd0446062c0e9819b00d21b6c0238f9100e1014625681e3119900be00e817f20fe00bc023c7bd119900be0bf87bd1b263aac256813700a100760258039008e05643de802f095a17f40c4801d013600240ad82d9010e04e40bf861d0bfa01d44344047809600e400e87bd005e011c0c4809b01fa17f4047407180e20844618408f80a606ba023c009009618742fe803901fa1ef401784ad021211f40c480830b760a7c0bf8195095a007404d81bd010e054406f80cf0656011c09f402f80720024025861d01fa17f4048802f003a3e9c099847c805f023c025802f02e205fc01c801d09221ef407e85fd03b61b7c11280b28123023c02584910f7a03f42fe81b900a6031a017c08f0096002430e80390bfa05740a7831101d2020c01c8009092205fc833897f0c3a1ef4048896b0b9e04b4017832a812300e40bf87bd0165023e01c815902b60b642fe80fd01ea11d2028c1a108d1012e3de80510656002201cc0fd0fd61ef401c817f090203ac02584a9138e038c797910f021612ac771819f011d012e07e87eb009616fc2e085b501d6038c0a9815707661bf424080090bfa013401985931a6102164018c91196a3dcc409405980b2106463f8bff02f232ba02ccbb5183205e46104053844a089c0b840518bd604aa020c131010602c404882cf096d00c616681a30e36173a008c05321fe0c941048011004e42ec07a80d9030e01640704011864a046c02990ff028e100410483251c02050c30080f50062004405782a300a210240a980f702b206b401280e1008606ec19980a503be0e1c08a804111fa0d3c7b3848f10ba211c09180851f8e14b2057c32500a6082401880f521fe051c2008e010106050c300909f066602940ba8041147a0d4c24780af0376077c0b981ef07c502be0ac8155011f02d44244053815e014c104832521760bcc02680010319014e0478073140a023c03980530ba6009c192856d1202224412182e71ede15cc19e87170bf20934341828d0291046e0e1803e81cf052c1984085810a118c66540b1810602c404840a980660082042c125023602140908af518c602a461440d58006173a05ac41d0169011e07390c905e61a44023813b0296123a023c0e7219220fc3488491019e035c06a80ff091e007407e8135008e) (ReplayFast.packedGroup 5 0xce00387eb0c02035c07288f50206052c78b80bf02c616e42df805080631fac00380d7006210841018f1b002e00ea018c00b003e001c08a810f09ee09f41438001005a395438a863715f601cc04e805f13a500b67b58f7d102900ae08f89a30dee147c80a4029820a03ca013c7eb0052009c007c011000e002c06b800f1646006c250849b02a6394a014c007001605dc0c7400f80220c9c00740278fd6009c0038004804f001c0eb4009801202aa011c00900c1007e0048e36803b0024199401b80120cc200cc00914fd005e004848e8027002400940078002025c0038327023500561938654800f0024008800711f63ed438686c70aa201840058f1b07c239dc4454007800e199443640078aa200444968fb504c63c4c38281411b9a018417f8529002224b400a8017000e006400d80bf048a004a00dc015000e05a4705824503ba20ec3a587dc80333ed4385868303320a2c077803502d5005e0018fb50e161a0c78d910d0d4e0f841f684990b72265c3ef8a2b09ee03bc6ea8fd8802b0044496800b0a9e1c146e6892f139a0c0438980608017002c00880c2801700240058a0f002a091c0698a06802b00240058a23002a1bac48440158012002c00083270181002e008860706621fac00580c3000210a400a82470be2034c4488a05073620442e980db032e1584480825f02ca031200ac0c300021fac00582dd1caa1c5431b8afb002a001448089ff04d60c9c0b28020802b00042a7400b8016030c00a86fb134202e200ac00b01860a1c46d400b8c0e0c9c0118327000200840e18055000b00140058011002e0054009801d000611fc2b5847120fe002c00d84ad002217fc00a80ff00320baa00ec00b002e000c00880ff107d006e00b80110016000c07f8080803334f419d803d0202014a00bc0050016000c23f801b0922271c00c80171dc620ea00dc00b01e100660028003017e002c23f89bb138e068477189750085005e098846921560ebc0dc400b8016000c23f80bd0926126c00a80010c1a1c5c35c80170022091c0618457113a1a5407d81410662092200bc00308fe0034000800b017a183438a863715f6100c4f58a150c0a00a42b8852103a2097c06181651dfa02e2005c003002a002c0e8801703220cc40528bfd00fa006424a808080330054001800b002e07441988191014a11fc0168005038a15ac0494017802a38da009c3310125002e0058245000e000c23f83af002a11a44e38131014a046441f400b848a001c001847f002a12b408e803d001633b419d8d4f1af63e44755867e8017288c22b8246800f001c0a5800309361254003815308de12042ff81570042))) (q (q (ReplayFast.packedGroup 4 0x3dac38a86370c0a1494282805f049a070416f8029004a1c6c0db861110cd00a63f581830051007600680270037004401b4019800e075c3f5400d80021fac003800d003a002c06b8203013a06cc0168019094e09040d58461017a0a243f580070016035c00e8019094e114c0168003002221cc28189c08033001c3f5800d0016035c10181b301a2037407a853f0a8e028400e8003013a0f24008818300360e7464d899f000e1fac00c800b01ae080c29f800d03660374068809d0792060c1ce806f005a0074001826300ba0d62016c7eb003a000c011401d80161fac00e84971e36008c3f58007001a007424b8203036609340168011006221cc173860e8063122c016c7eb003a125c008801f00163c6c018401d805a0074005402d813a002a00ec7eb000e003406b8fc3029900663f5800704fa0134179801d003234d40068d3b073200b469e849b199202ec005809d07d62e4c3578649016d00b600e827d009a01da00cc7eb000e035c005400d8fd60034069802d003200443f5802d001a034c018c287138100b627b802d0fd600340698022801b1fac003800d0057075c002400d8fd6000401884f7006a0034173802b048900d63f5803104fa00d40c1801720f203340064035802e09f400387eb02de12ac1b384a9212a3b0a018c0310015) (ReplayFast.packedGroup 3 0x240018021001e004c0c281631f8600ba009c7eb000e039406b892b02de12b421b80a71199003e3f5800701ca035c495815702ba05bc25681c7079214d421783b503723e9c10f40098fd6001c0068023017a183438b86b9002e002c0be800f002202e4489890b006e115c0ea8439123d00161b181ab00bd000e00387eb00320024001849109260004230818300c60014010803301ca24ac0f280a302ba004a004c01d002a1fac006800b0032000409b84610306004451581410011006600387eb030600640c4800a8033002c00680270172006400e801f0fd6001c00680e501ae24ac10183b5040a02742e9800100d6)) (q (ReplayFast.packedGroup 1 0x1fac015800b000600040108327001a000c004801a80071fac006800701ae000c01380b9048a004404e83c911e213cc002891c8013001c3f580d70002) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26120 : (runProg 6 (evenMask 217) (s26120,get4 s26120 0) p26120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h47 h62 h64 h78 h86 h87 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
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
  have u22 := (R u86 Z1076 86)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s26120 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4592 u45 45),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1038 53),(R (R Z5682 u38 38) u45 45),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,(R Z7013 u47 47),Z2083,Z2083⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z212 65),(R (R Z5227 u45 45) u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1300,(R (R Z5840 u48 48) u124 124),Z1300,Z1300⟩,⟨Z2430,(R Z7269 u47 47),Z2430,Z2430⟩,Z3563⟩,⟨⟨(R u15 Z512 15),(R (R Z5355 u38 38) u45 45),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z6390 u47 47),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2675,Z7578,Z2675,Z2675⟩,Z3866⟩,⟨⟨Z758,Z5499,Z758,Z758⟩,⟨Z1815,Z6734,Z1815,Z1815⟩,⟨(R Z2880 u64 64),(R Z7800 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4310⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4632 u45 45),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1115 86),(R Z5704 u38 38),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2189,Z7060,Z2189,Z2189⟩,Z3258⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z5262 u87 87) u103 103),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1334,Z5954,Z1334,Z1334⟩,⟨Z2499,(R Z7306 u64 64),Z2499,Z2499⟩,Z3614⟩,⟨⟨(R u4 Z560 4),(R Z5393 u45 45),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u86 Z1531 86),(R Z6492 u64 64),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u53 Z2722 53),(R Z7677 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z3930 u103 103)⟩,⟨⟨(R u86 Z891 86),(R (R Z5535 u48 48) u103 103),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u68 Z1853 68),Z6864,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2908,(R Z7842 u64 64),Z2908,Z2908⟩,(R Z4358 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4676,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1148,(R (R Z5751 u103 103) u124 124),Z1148,Z1148⟩,⟨Z2233,(R (R Z7142 u31 31) u47 47),Z2233,Z2233⟩,Z3353⟩,⟨⟨(R u68 Z365 68),(R (R Z5294 u48 48) u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1373,(R Z6098 u64 64),Z1373,Z1373⟩,⟨(R Z2582 u58 58),(R Z7422 u64 64),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3763⟩,⟨⟨Z599,(R Z5416 u124 124),Z599,Z599⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z6570 u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u117 Z2745 117),(R Z7709 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z4224 u45 45) u87 87)⟩,⟨⟨Z942,(R (R Z5563 u45 45) u124 124),Z942,Z942⟩,⟨Z1951,Z6910,Z1951,Z1951⟩,(R u121 Z2938 121),Z4408⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4728 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1239 57),(R Z5815 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2275,Z7195,Z2275,Z2275⟩,Z3425⟩,⟨⟨(R u65 Z422 65),(R Z5319 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1395 32),Z6274,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2639,Z7468,Z2639,Z2639⟩,Z3828⟩,⟨⟨(R u78 Z690 78),(R (R Z5461 u103 103) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1744,Z6654,Z1744,Z1744⟩,⟨Z2806,(R Z7758 u64 64),Z2806,Z2806⟩,(R Z4266 u38 38)⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5655 u38 38) u45 45) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2030,Z6964,Z2030,Z2030⟩,(R u57 Z3013 57),(R (R Z4502 u38 38) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4604,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5687 u38 38) u48 48),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u121 Z2125 121),(R Z7024 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z219 65),(R (R Z5232 u87 87) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1311 u58 58),(R (R Z5847 u48 48) u124 124),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z2450 u79 79),Z7278,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3574⟩,⟨⟨Z535,(R Z5362 u38 38),Z535,Z535⟩,⟨Z1485,(R Z6414 u31 31),Z1485,Z1485⟩,⟨Z2693,(R Z7596 u64 64),Z2693,Z2693⟩,Z3875⟩,⟨⟨Z811,Z5505,Z811,Z811⟩,⟨(R u4 Z1822 4),Z6787,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2893,(R (R Z7816 u47 47) u64 64),Z2893,Z2893⟩,(R Z4324 u38 38)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4638 u45 45) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1119 86),(R Z5721 u103 103),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2210 u47 47),(R Z7079 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3263⟩,⟨⟨Z334,(R (R Z5267 u87 87) u103 103),Z334,Z334⟩,⟨Z1338,Z6006,Z1338,Z1338⟩,⟨(R Z2503 u110 110),(R Z7365 u31 31),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3620⟩,⟨⟨(R u4 Z566 4),(R Z5398 u48 48),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1592,Z6502,Z1592,Z1592⟩,⟨(R u53 Z2729 53),(R Z7687 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z4196 u87 87)⟩,⟨⟨(R u86 Z897 86),(R (R Z5539 u103 103) u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1860 68),(R Z6873 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2920 57),(R Z4374 u38 38)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4683 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1154 u31 31),(R Z5792 u45 45),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2237,(R Z7160 u47 47),Z2237,Z2237⟩,Z3373⟩,⟨⟨(R u68 Z372 68),(R Z5299 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1379,Z6130,Z1379,Z1379⟩,⟨Z2601,(R Z7435 u31 31),Z2601,Z2601⟩,Z3780⟩,⟨⟨(R u78 Z634 78),Z5426,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1689 65),Z6602,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2751 117),Z7718,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4233 u87 87)⟩,⟨⟨(R Z964 u87 87),(R Z5568 u48 48),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1972 u110 110),(R Z6923 u31 31),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2944 121),(R Z4480 u38 38)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5201 u48 48) u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z5820 u45 45) u48 48) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7235 u47 47),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3488⟩,⟨⟨(R u65 Z430 65),Z5326,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1412 32),Z6310,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2658,(R Z7478 u64 64),Z2658,Z2658⟩,Z3833⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5478 u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1762 u106 106),Z6682,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2810 53),(R (R Z7767 u47 47) u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4284 u45 45)⟩,⟨⟨(R u68 Z999 68),(R (R Z5659 u38 38) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2055 u48 48),(R Z6981 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z3037 121),(R Z4520 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4621 u45 45) u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1103 86),(R Z5693 u38 38),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z7034 u47 47),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,(R (R (R Z3237 u31 31) u47 47) u61 61)⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),(R (R (R Z5250 u38 38) u45 45) u87 87),(R (R (R Z253 u14 14) u22 22) u38 38),(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨Z1317,Z5856,Z1317,Z1317⟩,⟨Z2485,(R Z7286 u64 64),Z2485,Z2485⟩,Z3585⟩,⟨⟨(R Z544 u79 79),(R (R Z5370 u103 103) u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1497,(R Z6446 u64 64),Z1497,Z1497⟩,⟨Z2705,(R Z7626 u64 64),Z2705,Z2705⟩,Z3880⟩,⟨⟨(R u65 Z845 65),(R (R Z5524 u38 38) u45 45),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),(R Z6828 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2899,(R Z7824 u47 47),Z2899,Z2899⟩,(R Z4340 u45 45)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4656 u48 48),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1123 86),(R (R Z5728 u45 45) u103 103),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2219,Z7120,Z2219,Z2219⟩,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨(R u4 Z341 4),(R Z5281 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1349,Z6054,Z1349,Z1349⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7382 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3691⟩,⟨⟨(R u68 Z581 68),Z5403,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z6529 u64 64),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u117 Z2737 117),(R Z7694 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R (R Z4206 u38 38) u87 87)⟩,⟨⟨Z905,Z5554,Z905,Z905⟩,⟨Z1865,(R Z6883 u64 64),Z1865,Z1865⟩,(R u57 Z2928 57),(R Z4390 u45 45)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4696,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u32 Z1191 32),(R Z5798 u48 48),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2241,(R Z7172 u64 64),Z2241,Z2241⟩,Z3380⟩,⟨⟨(R u68 Z379 68),(R (R Z5304 u87 87) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1387,Z6162,Z1387,Z1387⟩,⟨Z2608,(R Z7452 u64 64),Z2608,Z2608⟩,Z3789⟩,⟨⟨(R Z651 u79 79),(R Z5445 u38 38),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1700 65),Z6622,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z7731 u47 47) u64 64),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,(R Z4240 u87 87)⟩,⟨⟨(R Z969 u87 87),Z5573,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1976 u110 110),(R Z6931 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2999,(R (R Z4488 u38 38) u48 48)⟩⟩,⟨⟨⟨Z175,(R (R Z5210 u38 38) u87 87),Z175,Z175⟩,⟨(R u121 Z1271 121),(R (R Z5825 u45 45) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2336,(R Z7245 u47 47),Z2336,Z2336⟩,Z3495⟩,⟨⟨(R Z461 u14 14),(R Z5332 u45 45),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1423,Z6330,Z1423,Z1423⟩,⟨Z2662,(R (R Z7487 u47 47) u64 64),Z2662,Z2662⟩,Z3841⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5484 u45 45),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1770,(R (R Z6706 u47 47) u64 64),Z1770,Z1770⟩,⟨(R u53 Z2820 53),(R (R Z7779 u31 31) u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4293⟩,⟨⟨(R u68 Z1008 68),(R (R Z5673 u38 38) u48 48),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2070,(R Z6991 u64 64),Z2070,Z2070⟩,(R u121 Z3041 121),(R Z4532 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4626 u45 45),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1108 86),(R Z5698 u38 38),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z7045,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3246⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z5254 u38 38) u87 87),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1328,(R Z5863 u124 124),Z1328,Z1328⟩,⟨Z2489,(R Z7298 u31 31),Z2489,Z2489⟩,Z3594⟩,⟨⟨(R u4 Z551 4),(R Z5387 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1501 32),Z6470,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2716 u124 124),(R (R Z7659 u31 31) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3884⟩,⟨⟨Z864,(R Z5528 u38 38),Z864,Z864⟩,⟨(R u4 Z1837 4),(R Z6838 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2904,(R Z7834 u47 47),Z2904,Z2904⟩,Z4353⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4664 u48 48) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1127 86),(R (R (R Z5735 u48 48) u103 103) u124 124),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2224,Z7132,Z2224,Z2224⟩,Z3339⟩,⟨⟨(R u4 Z351 4),(R (R Z5287 u45 45) u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1367 u31 31),Z6078,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7397 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3719⟩,⟨⟨(R u68 Z589 68),(R Z5409 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1620 32),Z6550,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u117 Z2741 117),(R (R Z7702 u31 31) u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4220 u87 87)⟩,⟨⟨Z935,(R (R Z5559 u45 45) u48 48),Z935,Z935⟩,⟨(R u117 Z1907 117),(R Z6898 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2933 121),Z4400⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4708,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1221 86),Z5807,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u42 Z2246 42),(R Z7185 u47 47),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3417⟩,⟨⟨(R u1 Z392 1),Z5313,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,Z6214,Z1391,Z1391⟩,⟨Z2613,Z7461,Z2613,Z2613⟩,Z3806⟩,⟨⟨(R u78 Z683 78),(R (R Z5451 u38 38) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u42 Z1726 42),(R Z6642 u47 47),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7740 u31 31) u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z4254⟩,⟨⟨(R u4 Z978 4),Z5580,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1990,Z6940,Z1990,Z1990⟩,(R u57 Z3003 57),(R Z4494 u38 38)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z5218 u87 87),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 Z1279 121),(R Z5831 u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2345 u110 110),(R Z7260 u31 31),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3506⟩,⟨⟨(R Z490 u106 106),(R Z5337 u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6346 u64 64),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2667,(R Z7530 u64 64),Z2667,Z2667⟩,Z3860⟩,⟨⟨(R u15 Z716 15),(R Z5493 u48 48),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1782,Z6725,Z1782,Z1782⟩,⟨(R u117 Z2834 117),(R (R Z7788 u31 31) u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4300⟩,⟨⟨(R u68 Z1015 68),(R (R Z5677 u38 38) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2078 u103 103),(R Z7004 u31 31),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R (R Z3075 u58 58) u64 64),(R (R Z4542 u103 103) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4594 u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1039 53),(R (R Z5683 u38 38) u45 45),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7015 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨(R u65 Z213 65),(R (R Z5228 u48 48) u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1302,(R Z5842 u48 48),Z1302,Z1302⟩,⟨Z2433,Z7273,Z2433,Z2433⟩,Z3566⟩,⟨⟨Z517,(R (R Z5356 u38 38) u48 48),Z517,Z517⟩,⟨(R (R Z1471 u31 31) u61 61),Z6394,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2677,Z7580,Z2677,Z2677⟩,Z3868⟩,⟨⟨(R u78 Z797 78),(R Z5500 u124 124),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1816 u103 103),Z6740,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2881 u64 64),Z7801,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4312⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4634 u45 45),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1116 86),(R (R Z5706 u38 38) u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2193,Z7063,Z2193,Z2193⟩,Z3259⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z5263 u87 87) u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1335,Z5982,Z1335,Z1335⟩,⟨Z2500,(R Z7342 u64 64),Z2500,Z2500⟩,Z3615⟩,⟨⟨(R u4 Z561 4),(R (R Z5394 u45 45) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1532 78),Z6493,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2724 53),(R Z7679 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3954⟩,⟨⟨Z892,(R Z5536 u103 103),Z892,Z892⟩,⟨(R u68 Z1854 68),(R Z6868 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2909,(R (R Z7847 u47 47) u64 64),Z2909,Z2909⟩,(R Z4360 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4678,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1150 u31 31),(R (R Z5789 u45 45) u48 48),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2234,(R (R Z7144 u31 31) u64 64),Z2234,Z2234⟩,Z3355⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5295 u48 48) u87 87) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1374,(R Z6100 u64 64),Z1374,Z1374⟩,⟨(R Z2585 u58 58),(R Z7431 u47 47),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3775⟩,⟨⟨(R u78 Z631 78),(R Z5419 u38 38),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z6590 u31 31) u47 47),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u117 Z2747 117),(R Z7711 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4228 u48 48) u87 87)⟩,⟨⟨Z945,(R Z5565 u45 45),Z945,Z945⟩,⟨Z1957,Z6912,Z1957,Z1957⟩,(R u121 Z2939 121),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5194 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1242 57),(R (R Z5817 u45 45) u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7199 u47 47),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3427⟩,⟨⟨(R u65 Z424 65),(R Z5320 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,(R Z6290 u64 64),Z1398,Z1398⟩,⟨Z2645,(R Z7471 u47 47),Z2645,Z2645⟩,Z3829⟩,⟨⟨(R u78 Z692 78),(R Z5473 u45 45),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1750,(R Z6662 u47 47),Z1750,Z1750⟩,⟨(R u53 Z2807 53),(R Z7760 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4270 u103 103)⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5656 u38 38) u48 48) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2040,(R Z6970 u64 64),Z2040,Z2040⟩,(R u57 Z3014 57),(R (R Z4504 u38 38) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4606,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5688 u38 38) u48 48),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u121 Z2126 121),(R Z7026 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨Z225,(R Z5234 u87 87),Z225,Z225⟩,⟨(R Z1313 u58 58),(R Z5849 u48 48),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7280 u47 47),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3575⟩,⟨⟨(R Z540 u79 79),(R (R Z5365 u45 45) u103 103),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1487,Z6418,Z1487,Z1487⟩,⟨Z2695,(R (R Z7604 u31 31) u64 64),Z2695,Z2695⟩,Z3876⟩,⟨⟨(R u1 Z814 1),(R Z5507 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),(R Z6790 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2894,(R Z7817 u64 64),Z2894,Z2894⟩,(R Z4328 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4640 u45 45) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1120 86),(R (R (R Z5725 u45 45) u48 48) u103 103),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2212 u47 47),(R Z7117 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3298⟩,⟨⟨(R u4 Z335 4),(R (R Z5277 u45 45) u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1339,Z6034,Z1339,Z1339⟩,⟨(R Z2504 u110 110),(R (R Z7367 u31 31) u47 47),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3635⟩,⟨⟨(R u68 Z574 68),(R Z5399 u48 48),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6510,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u53 Z2732 53),(R Z7688 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4198 u87 87)⟩,⟨⟨Z899,(R Z5541 u103 103),Z899,Z899⟩,⟨(R u68 Z1862 68),Z6876,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2921 57),(R Z4376 u38 38)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4684 u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1155 u31 31),(R (R Z5793 u45 45) u124 124),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2238,(R Z7162 u64 64),Z2238,Z2238⟩,Z3375⟩,⟨⟨(R u68 Z373 68),(R (R Z5300 u87 87) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1381,Z6138,Z1381,Z1381⟩,⟨Z2602,(R Z7441 u47 47),Z2602,Z2602⟩,Z3784⟩,⟨⟨(R u78 Z635 78),Z5427,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1692 65),Z6606,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2752 117),(R Z7720 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z4234 u87 87)⟩,⟨⟨(R Z966 u87 87),(R (R Z5569 u48 48) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1973,Z6924,Z1973,Z1973⟩,(R u121 Z2945 121),(R (R Z4482 u38 38) u45 45)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5204 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1265 121),(R (R Z5822 u45 45) u48 48),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2293 u124 124),(R Z7237 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3489⟩,⟨⟨(R u65 Z431 65),(R Z5328 u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1413 32),(R Z6314 u31 31),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2659,(R Z7480 u47 47),Z2659,Z2659⟩,Z3835⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5481 u45 45) u48 48),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1763 u106 106),(R Z6685 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2817 53),(R Z7768 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4286 u48 48)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5660 u38 38) u103 103) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2056 u38 38) u48 48),Z6982,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u121 Z3038 121),(R (R Z4522 u45 45) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4622 u45 45) u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1104 86),(R Z5694 u38 38),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u42 Z2140 42),(R (R Z7035 u47 47) u64 64),(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3243⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z5251 u38 38) u48 48) u87 87),(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨Z1325,(R Z5857 u124 124),Z1325,Z1325⟩,⟨Z2486,(R Z7290 u47 47),Z2486,Z2486⟩,Z3589⟩,⟨⟨(R Z545 u79 79),(R Z5382 u45 45),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1498,Z6450,Z1498,Z1498⟩,⟨(R Z2713 u124 124),(R (R Z7631 u47 47) u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3881⟩,⟨⟨(R u65 Z849 65),(R (R Z5525 u38 38) u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),(R Z6830 u31 31),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2901,(R Z7826 u64 64),Z2901,Z2901⟩,(R Z4344 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4658 u48 48),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1124 86),(R (R (R Z5729 u45 45) u103 103) u124 124),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2220,Z7123,Z2220,Z2220⟩,(R (R (R Z3316 u96 96) u124 124) u126 126)⟩,⟨⟨(R u4 Z345 4),(R (R Z5282 u87 87) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1363 u31 31),Z6058,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7387 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3692⟩,⟨⟨(R u68 Z583 68),Z5404,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z6530 u64 64),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u117 Z2738 117),(R Z7696 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R (R Z4208 u38 38) u87 87)⟩,⟨⟨(R u86 Z908 86),Z5555,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z4392 u45 45)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4698 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1200 32),(R Z5801 u48 48),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2242,(R Z7179 u31 31),Z2242,Z2242⟩,Z3412⟩,⟨⟨Z384,(R (R Z5307 u87 87) u124 124),Z384,Z384⟩,⟨Z1388,(R Z6166 u64 64),Z1388,Z1388⟩,⟨Z2609,(R Z7456 u31 31),Z2609,Z2609⟩,Z3792⟩,⟨⟨(R u78 Z679 78),(R (R Z5446 u38 38) u45 45),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1703 65),(R Z6626 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7732 u64 64),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,(R (R Z4242 u87 87) u124 124)⟩,⟨⟨Z970,(R Z5574 u124 124),Z970,Z970⟩,⟨Z1978,(R Z6937 u31 31),Z1978,Z1978⟩,(R u57 Z3000 57),(R Z4490 u38 38)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5213 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1274 121),(R Z5827 u45 45),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2339,(R Z7247 u64 64),Z2339,Z2339⟩,Z3498⟩,⟨⟨(R u78 Z467 78),(R Z5333 u48 48),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6338 u47 47),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2663,(R Z7488 u64 64),Z2663,Z2663⟩,Z3854⟩,⟨⟨(R u15 Z706 15),(R (R Z5485 u45 45) u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1771,(R Z6710 u64 64),Z1771,Z1771⟩,⟨(R u53 Z2821 53),(R (R Z7781 u31 31) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4294⟩,⟨⟨(R u68 Z1010 68),(R Z5674 u38 38),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2071,(R Z6998 u47 47),Z2071,Z2071⟩,Z3072,(R Z4536 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4628 u45 45),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1110 86),(R (R Z5699 u38 38) u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u42 Z2151 42),Z7048,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3247⟩,⟨⟨(R u86 Z270 86),(R (R (R Z5255 u38 38) u87 87) u124 124),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1329,Z5865,Z1329,Z1329⟩,⟨Z2490,Z7299,Z2490,Z2490⟩,Z3595⟩,⟨⟨(R u4 Z554 4),(R (R Z5390 u45 45) u48 48),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6474,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R Z2717 u124 124),(R Z7664 u47 47),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3885⟩,⟨⟨(R Z885 u22 22),(R (R Z5529 u38 38) u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1838 4),(R Z6847 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2905,Z7835,Z2905,Z2905⟩,Z4354⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4670 u48 48),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1128 86),(R Z5739 u103 103),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2225,(R Z7136 u64 64),Z2225,Z2225⟩,Z3341⟩,⟨⟨(R u4 Z352 4),(R (R Z5288 u45 45) u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1368,Z6082,Z1368,Z1368⟩,⟨Z2560,Z7398,Z2560,Z2560⟩,Z3721⟩,⟨⟨(R u68 Z590 68),Z5411,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1623 32),Z6562,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2742 117),(R Z7703 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z4221 u45 45) u87 87)⟩,⟨⟨Z938,(R Z5560 u45 45),Z938,Z938⟩,⟨(R u117 Z1914 117),(R Z6900 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2934 121),Z4402⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4710 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1224 86),(R Z5808 u124 124),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u42 Z2258 42),(R Z7187 u64 64),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3418⟩,⟨⟨(R u1 Z398 1),(R Z5315 u38 38),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,Z6226,Z1392,Z1392⟩,⟨Z2623,Z7462,Z2623,Z2623⟩,Z3823⟩,⟨⟨(R u78 Z684 78),(R Z5453 u38 38),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1735 u38 38),Z6646,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u117 Z2785 117),Z7743,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4256⟩,⟨⟨(R u4 Z980 4),(R Z5581 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2001 u47 47),(R Z6943 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z3010 57),(R Z4496 u38 38)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5223 u38 38) u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),(R (R Z5832 u45 45) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2346 u110 110),(R (R Z7262 u31 31) u47 47),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3536⟩,⟨⟨Z493,Z5339,Z493,Z493⟩,⟨(R (R Z1446 u96 96) u124 124),Z6362,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2668,(R (R Z7538 u31 31) u64 64),Z2668,Z2668⟩,Z3861⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z5494,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1805,Z6726,Z1805,Z1805⟩,⟨(R u117 Z2843 117),(R (R Z7790 u31 31) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4302 u124 124)⟩,⟨⟨(R u68 Z1016 68),(R Z5679 u38 38),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2079 u103 103),(R (R Z7006 u31 31) u47 47),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R (R Z3078 u58 58) u64 64),(R (R Z4544 u103 103) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4596 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1041 53),(R (R (R Z5684 u38 38) u45 45) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2121 121),(R Z7019 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z214 65),(R Z5230 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1305,(R (R Z5844 u48 48) u124 124),Z1305,Z1305⟩,⟨Z2439,(R Z7275 u47 47),Z2439,Z2439⟩,Z3568⟩,⟨⟨Z522,(R Z5359 u38 38),Z522,Z522⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z6398 u64 64),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2678,Z7586,Z2678,Z2678⟩,Z3873⟩,⟨⟨(R u78 Z799 78),Z5502,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1817 u103 103),(R Z6745 u47 47),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2883 u64 64),(R Z7805 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4635 u45 45),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1117 86),(R (R Z5717 u45 45) u103 103),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2198,Z7074,Z2198,Z2198⟩,Z3260⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z5264 u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1336,Z5986,Z1336,Z1336⟩,⟨(R Z2501 u110 110),(R Z7352 u64 64),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3616⟩,⟨⟨(R u4 Z563 4),(R Z5396 u45 45),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6494,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u53 Z2725 53),(R Z7681 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z4190 u87 87)⟩,⟨⟨Z894,(R Z5537 u103 103),Z894,Z894⟩,⟨(R u68 Z1857 68),Z6869,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2910,(R Z7848 u64 64),Z2910,Z2910⟩,Z4366⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4680,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1151 u31 31),(R Z5790 u45 45),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2235,(R Z7151 u64 64),Z2235,Z2235⟩,Z3357⟩,⟨⟨(R u68 Z367 68),(R (R Z5297 u48 48) u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1375,Z6122,Z1375,Z1375⟩,⟨Z2598,(R Z7433 u64 64),Z2598,Z2598⟩,Z3776⟩,⟨⟨(R u78 Z632 78),(R Z5424 u48 48),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1663 1),(R (R Z6598 u31 31) u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2748 117),(R Z7715 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4230 u87 87)⟩,⟨⟨Z952,(R Z5566 u48 48),Z952,Z952⟩,⟨Z1963,(R Z6914 u47 47),Z1963,Z1963⟩,(R u121 Z2942 121),(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5199 u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1248 57),(R (R Z5818 u45 45) u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2290 u106 106),(R Z7201 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3460⟩,⟨⟨(R u65 Z427 65),Z5322,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1401 32),Z6302,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2646,(R Z7473 u64 64),Z2646,Z2646⟩,Z3830⟩,⟨⟨(R u78 Z695 78),(R Z5474 u48 48),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1760 u106 106),Z6666,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2808 53),(R Z7762 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4272 u103 103)⟩,⟨⟨(R u4 Z989 4),(R (R Z5657 u38 38) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6973 u31 31),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u57 Z3015 57),(R Z4510 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4608,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5690 u38 38) u48 48) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2128 121),(R Z7028 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩,⟨⟨Z228,(R (R (R Z5247 u38 38) u87 87) u103 103),Z228,Z228⟩,⟨(R Z1314 u58 58),(R (R Z5851 u48 48) u124 124),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7282 u64 64),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3577⟩,⟨⟨(R Z541 u79 79),(R (R Z5366 u48 48) u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1495,Z6422,Z1495,Z1495⟩,⟨Z2699,(R Z7617 u64 64),Z2699,Z2699⟩,Z3877⟩,⟨⟨(R u65 Z840 65),(R (R Z5521 u38 38) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),(R Z6792 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2895,Z7818,Z2895,Z2895⟩,Z4336⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4646 u45 45),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1121 86),(R (R Z5726 u45 45) u103 103),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2215 u47 47),Z7118,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R (R Z3312 u96 96) u124 124) u126 126)⟩,⟨⟨(R u4 Z339 4),(R (R Z5278 u48 48) u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1340,Z6046,Z1340,Z1340⟩,⟨(R Z2506 u110 110),(R (R Z7369 u31 31) u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3684⟩,⟨⟨(R u68 Z577 68),(R (R Z5400 u48 48) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6514,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u53 Z2735 53),Z7689,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4200 u87 87)⟩,⟨⟨(R u86 Z901 86),(R Z5551 u45 45),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1863 68),(R Z6877 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2922 57),Z4386⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4690,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,(R Z5796 u48 48),Z1182,Z1182⟩,⟨Z2239,(R Z7166 u64 64),Z2239,Z2239⟩,Z3376⟩,⟨⟨(R u68 Z377 68),(R Z5302 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1384,Z6150,Z1384,Z1384⟩,⟨Z2606,(R Z7443 u64 64),Z2606,Z2606⟩,Z3786⟩,⟨⟨Z644,(R Z5428 u124 124),Z644,Z644⟩,⟨(R u65 Z1694 65),Z6610,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2753,(R Z7722 u64 64),Z2753,Z2753⟩,(R Z4236 u87 87)⟩,⟨⟨Z967,(R Z5571 u48 48),Z967,Z967⟩,⟨(R Z1974 u110 110),Z6925,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2981 121),(R (R Z4484 u38 38) u45 45)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5207 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),(R Z5823 u45 45),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7238,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3491⟩,⟨⟨Z436,(R Z5329 u103 103),Z436,Z436⟩,⟨Z1418,Z6318,Z1418,Z1418⟩,⟨Z2660,(R Z7482 u64 64),Z2660,Z2660⟩,Z3837⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5482 u45 45),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1764 u106 106),(R Z6686 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2818 53),(R Z7771 u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4288 u48 48)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5662 u38 38) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2067,(R Z6983 u31 31),Z2067,Z2067⟩,(R u121 Z3039 121),(R (R Z4524 u45 45) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4623 u45 45) u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1105 86),(R (R Z5695 u38 38) u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z7036 u64 64),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3244⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R (R Z5252 u38 38) u87 87),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1326,Z5859,Z1326,Z1326⟩,⟨Z2487,(R (R Z7291 u47 47) u64 64),Z2487,Z2487⟩,Z3591⟩,⟨⟨Z546,(R Z5383 u48 48),Z546,Z546⟩,⟨Z1499,Z6454,Z1499,Z1499⟩,⟨(R Z2714 u124 124),(R Z7642 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3882⟩,⟨⟨(R u65 Z851 65),(R Z5526 u38 38),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),Z6834,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2902,(R (R Z7831 u47 47) u64 64),Z2902,Z2902⟩,Z4348⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4660 u48 48),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1125 86),(R (R Z5732 u48 48) u103 103),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2221,(R Z7127 u64 64),Z2221,Z2221⟩,Z3317⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5285 u45 45) u48 48) u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1364 u31 31),Z6070,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7391 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3696⟩,⟨⟨(R u68 Z586 68),Z5407,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1617 32),(R Z6534 u31 31),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u117 Z2739 117),(R Z7699 u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R (R Z4212 u87 87) u103 103)⟩,⟨⟨Z914,(R Z5556 u124 124),Z914,Z914⟩,⟨(R u117 Z1903 117),Z6893,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2930 121),(R Z4396 u48 48)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4700 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1202 32),Z5803,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2244 42),Z7180,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3413⟩,⟨⟨Z387,(R Z5309 u87 87),Z387,Z387⟩,⟨Z1389,Z6194,Z1389,Z1389⟩,⟨Z2610,(R (R Z7458 u31 31) u47 47),Z2610,Z2610⟩,Z3801⟩,⟨⟨(R u78 Z680 78),(R Z5448 u38 38),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1706,Z6630,Z1706,Z1706⟩,⟨(R u117 Z2780 117),(R Z7736 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R (R Z4244 u87 87) u124 124)⟩,⟨⟨(R u4 Z973 4),Z5576,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1981,Z6938,Z1981,Z1981⟩,(R u57 Z3001 57),(R Z4492 u38 38)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5214 u45 45) u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1276 121),(R Z5828 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u110 110),(R Z7254 u47 47),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3500⟩,⟨⟨(R u78 Z472 78),Z5335,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z6340 u47 47),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2665,Z7490,Z2665,Z2665⟩,Z3858⟩,⟨⟨(R u15 Z707 15),(R Z5490 u48 48),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1773,Z6716,Z1773,Z1773⟩,⟨(R u53 Z2822 53),(R (R Z7784 u31 31) u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4296⟩,⟨⟨(R u68 Z1012 68),(R Z5675 u38 38),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2073,(R Z7000 u64 64),Z2073,Z2073⟩,(R (R Z3073 u58 58) u64 64),(R Z4538 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4629 u45 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1113 86),(R Z5701 u38 38),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z7050 u47 47),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3256⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z5257 u38 38) u87 87),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1330,(R Z5867 u124 124),Z1330,Z1330⟩,⟨Z2497,Z7300,Z2497,Z2497⟩,Z3596⟩,⟨⟨(R u4 Z555 4),(R Z5391 u45 45),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u62 Z1507 62),Z6486,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2718 u124 124),(R Z7666 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3886⟩,⟨⟨(R Z887 u22 22),(R Z5531 u38 38),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1848 68),(R (R Z6855 u31 31) u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2906,(R Z7836 u64 64),Z2906,Z2906⟩,Z4355⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4672 u48 48),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,(R Z5742 u103 103),Z1135,Z1135⟩,⟨Z2228,(R Z7137 u31 31),Z2228,Z2228⟩,Z3351⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5289 u45 45) u87 87) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1370,(R Z6090 u47 47),Z1370,Z1370⟩,⟨Z2576,Z7409,Z2576,Z2576⟩,Z3727⟩,⟨⟨(R u68 Z592 68),(R Z5412 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z6566 u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u117 Z2743 117),(R (R Z7704 u31 31) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R (R Z4222 u45 45) u87 87)⟩,⟨⟨Z940,(R Z5561 u45 45),Z940,Z940⟩,⟨(R u117 Z1917 117),(R Z6908 u31 31),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2936 121),Z4404⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4712 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5811 u124 124),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2267 u48 48),(R Z7193 u31 31),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3422⟩,⟨⟨(R u65 Z415 65),(R Z5316 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z6230 u64 64),Z1393,Z1393⟩,⟨Z2634,Z7463,Z2634,Z2634⟩,Z3826⟩,⟨⟨(R u78 Z686 78),(R Z5458 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1739,(R Z6649 u64 64),Z1739,Z1739⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7747 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z4258⟩,⟨⟨(R u4 Z982 4),Z5583,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2002 u47 47),(R Z6945 u64 64),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u57 Z3011 57),(R Z4498 u38 38)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5224 u87 87) u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,(R Z5834 u45 45),Z1288,Z1288⟩,⟨Z2347,(R (R Z7264 u31 31) u64 64),Z2347,Z2347⟩,Z3540⟩,⟨⟨(R u15 Z500 15),(R (R Z5352 u38 38) u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1447,Z6370,Z1447,Z1447⟩,⟨Z2671,(R Z7560 u64 64),Z2671,Z2671⟩,Z3862⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z5495,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R Z1813 u103 103),(R Z6728 u47 47),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2859,(R (R (R Z7795 u31 31) u47 47) u64 64),Z2859,Z2859⟩,(R Z4303 u124 124)⟩,⟨⟨Z1023,(R (R (R Z5680 u38 38) u45 45) u48 48),Z1023,Z1023⟩,⟨(R Z2081 u103 103),(R (R Z7008 u31 31) u64 64),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4552 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4599,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5686 u38 38) u45 45),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u121 Z2123 121),(R Z7021 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3211⟩,⟨⟨(R u65 Z218 65),(R Z5231 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1310 u58 58),(R Z5846 u48 48),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7277 u64 64),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3572⟩,⟨⟨Z529,(R (R Z5360 u38 38) u124 124),Z529,Z529⟩,⟨Z1476,Z6410,Z1476,Z1476⟩,⟨Z2684,(R Z7587 u64 64),Z2684,Z2684⟩,Z3874⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5503 u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1818,(R Z6761 u47 47),Z1818,Z1818⟩,⟨Z2891,(R Z7811 u64 64),Z2891,Z2891⟩,(R Z4322 u38 38)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4636 u45 45),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1118 86),(R (R Z5718 u48 48) u103 103),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2209,Z7077,Z2209,Z2209⟩,Z3261⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z5265 u87 87) u103 103) u124 124),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1337,Z5998,Z1337,Z1337⟩,⟨(R Z2502 u110 110),(R Z7361 u64 64),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3619⟩,⟨⟨(R u4 Z564 4),(R Z5397 u48 48),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6498 u31 31),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u53 Z2726 53),(R (R Z7686 u47 47) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R Z4192 u87 87)⟩,⟨⟨(R u86 Z895 86),(R Z5538 u103 103),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1859 68),Z6872,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2911,(R (R Z7852 u47 47) u64 64),Z2911,Z2911⟩,Z4368⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4682 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1153 u31 31),(R Z5791 u45 45),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2236,(R Z7155 u47 47),Z2236,Z2236⟩,Z3359⟩,⟨⟨(R u68 Z371 68),(R Z5298 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1377,Z6126,Z1377,Z1377⟩,⟨Z2600,Z7434,Z2600,Z2600⟩,Z3778⟩,⟨⟨(R u78 Z633 78),Z5425,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u1 Z1666 1),(R (R Z6600 u31 31) u64 64),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2749 117),(R Z7717 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4232 u87 87)⟩,⟨⟨Z958,(R Z5567 u48 48),Z958,Z958⟩,⟨(R Z1971 u110 110),(R Z6916 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2943 121),(R (R Z4472 u38 38) u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5200 u45 45) u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1253 57),(R (R Z5819 u45 45) u48 48),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7226 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3465⟩,⟨⟨(R u65 Z428 65),Z5323,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1407 32),Z6306,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2649,(R Z7476 u47 47),Z2649,Z2649⟩,Z3832⟩,⟨⟨(R u78 Z699 78),Z5477,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1761,(R Z6678 u47 47),Z1761,Z1761⟩,⟨(R u53 Z2809 53),(R Z7766 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4282 u45 45)⟩,⟨⟨(R u4 Z990 4),(R (R Z5658 u38 38) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2053 u38 38),(R Z6979 u47 47),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u121 Z3036 121),(R Z4512 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4612 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),(R (R Z5692 u38 38) u48 48),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2131 u106 106),(R Z7030 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z5249 u38 38) u87 87),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1316,(R Z5854 u124 124),Z1316,Z1316⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7284 u47 47),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3579⟩,⟨⟨Z543,(R Z5369 u103 103),Z543,Z543⟩,⟨Z1496,Z6430,Z1496,Z1496⟩,⟨Z2704,(R Z7622 u64 64),Z2704,Z2704⟩,Z3879⟩,⟨⟨(R u65 Z843 65),(R Z5523 u38 38),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),Z6812,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2897,(R Z7822 u64 64),Z2897,Z2897⟩,(R Z4338 u45 45)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4648 u45 45),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1122 86),(R (R Z5727 u45 45) u103 103),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2216,(R Z7119 u31 31),Z2216,Z2216⟩,(R (R (R Z3313 u96 96) u124 124) u126 126)⟩,⟨⟨(R u4 Z340 4),(R Z5279 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1341,Z6050,Z1341,Z1341⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7372,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3690⟩,⟨⟨(R u68 Z580 68),(R Z5402 u48 48),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6526,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7692,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,(R (R Z4205 u38 38) u87 87)⟩,⟨⟨(R u86 Z903 86),(R Z5552 u48 48),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1864 68),(R (R Z6882 u47 47) u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2927 57),Z4388⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4692,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1190 32),(R Z5797 u48 48),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2240,(R (R Z7171 u47 47) u64 64),Z2240,Z2240⟩,Z3378⟩,⟨⟨(R u68 Z378 68),(R Z5303 u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1386,(R Z6158 u47 47),Z1386,Z1386⟩,⟨Z2607,(R Z7450 u47 47),Z2607,Z2607⟩,Z3787⟩,⟨⟨Z645,Z5430,Z645,Z645⟩,⟨(R u65 Z1698 65),(R Z6618 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2754 53),(R Z7726 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4238 u87 87)⟩,⟨⟨(R Z968 u87 87),Z5572,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1975 u110 110),(R Z6929 u47 47),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z4486 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5208 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),(R Z5824 u45 45),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2334,(R Z7239 u31 31),Z2334,Z2334⟩,Z3493⟩,⟨⟨Z440,Z5331,Z440,Z440⟩,⟨Z1422,Z6326,Z1422,Z1422⟩,⟨Z2661,(R Z7486 u47 47),Z2661,Z2661⟩,Z3839⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5483 u45 45),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1765,(R Z6702 u47 47),Z1765,Z1765⟩,⟨(R u53 Z2819 53),(R (R Z7773 u31 31) u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4290⟩,⟨⟨(R u68 Z1006 68),(R (R Z5672 u38 38) u45 45),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2068,(R Z6989 u47 47),Z2068,Z2068⟩,(R u121 Z3040 121),(R (R Z4528 u48 48) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4624 u45 45) u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1107 86),(R Z5697 u38 38),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z7037,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3245⟩,⟨⟨(R u78 Z263 78),(R (R Z5253 u38 38) u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1327,(R Z5861 u124 124),Z1327,Z1327⟩,⟨Z2488,(R Z7292 u64 64),Z2488,Z2488⟩,Z3593⟩,⟨⟨(R u4 Z548 4),Z5386,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1500,Z6462,Z1500,Z1500⟩,⟨Z2715,(R Z7651 u64 64),Z2715,Z2715⟩,Z3883⟩,⟨⟨Z859,(R Z5527 u38 38),Z859,Z859⟩,⟨(R u4 Z1836 4),(R Z6836 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2903,(R Z7832 u64 64),Z2903,Z2903⟩,Z4352⟩⟩,⟨⟨⟨Z88,(R (R Z4662 u48 48) u124 124),Z88,Z88⟩,⟨(R u86 Z1126 86),(R (R Z5734 u48 48) u103 103),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2222,Z7129,Z2222,Z2222⟩,Z3331⟩,⟨⟨(R u4 Z347 4),(R (R Z5286 u45 45) u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1366 u31 31),Z6074,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7396 u47 47) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3708⟩,⟨⟨(R u68 Z587 68),Z5408,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1618 32),Z6538,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u117 Z2740 117),(R Z7700 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4218 u87 87)⟩,⟨⟨Z917,Z5558,Z917,Z917⟩,⟨(R u117 Z1905 117),Z6896,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2932 121),Z4398⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4706,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1205 u22 22),(R Z5804 u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u42 Z2245 42),Z7181,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3415⟩,⟨⟨(R u1 Z389 1),(R (R Z5311 u87 87) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,Z6202,Z1390,Z1390⟩,⟨Z2611,(R (R Z7460 u31 31) u64 64),Z2611,Z2611⟩,Z3803⟩,⟨⟨(R u78 Z681 78),(R Z5450 u38 38),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1712,Z6634,Z1712,Z1712⟩,⟨(R u117 Z2782 117),(R (R Z7738 u31 31) u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4252 u87 87)⟩,⟨⟨(R u4 Z976 4),Z5577,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1984,Z6939,Z1984,Z1984⟩,(R u57 Z3002 57),(R Z4493 u38 38)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5217 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1277 121),(R (R Z5829 u45 45) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u110 110),(R Z7256 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3505⟩,⟨⟨(R u78 Z478 78),Z5336,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1444 u124 124),Z6342,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2666,(R Z7511 u64 64),Z2666,Z2666⟩,Z3859⟩,⟨⟨(R u15 Z710 15),(R (R Z5491 u48 48) u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1776,Z6719,Z1776,Z1776⟩,⟨(R u117 Z2833 117),(R (R Z7786 u31 31) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4298⟩,⟨⟨(R u68 Z1013 68),(R Z5676 u38 38),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2076,(R Z7002 u31 31),Z2076,Z2076⟩,(R (R Z3074 u58 58) u64 64),(R Z4540 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4630 u45 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1114 86),(R (R Z5702 u38 38) u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R (R u42 Z2160 42) u58 58),Z7053,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3257⟩,⟨⟨(R u15 Z301 15),(R (R (R Z5260 u45 45) u87 87) u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1331,(R Z5870 u124 124),Z1331,Z1331⟩,⟨Z2498,(R Z7304 u47 47),Z2498,Z2498⟩,Z3613⟩,⟨⟨(R u4 Z557 4),(R Z5392 u45 45),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z6490 u64 64),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u53 Z2721 53),(R Z7672 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3914⟩,⟨⟨Z888,(R (R Z5534 u45 45) u103 103),Z888,Z888⟩,⟨(R u68 Z1851 68),Z6863,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2907,(R (R Z7841 u47 47) u64 64),Z2907,Z2907⟩,Z4356⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4673,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1141,(R (R Z5747 u103 103) u124 124),Z1141,Z1141⟩,⟨Z2230,(R Z7140 u31 31),Z2230,Z2230⟩,Z3352⟩,⟨⟨(R u68 Z361 68),(R (R Z5291 u45 45) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1372,Z6094,Z1372,Z1372⟩,⟨(R Z2581 u58 58),Z7421,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3756⟩,⟨⟨Z595,Z5414,Z595,Z595⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z6568 u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u117 Z2744 117),Z7707,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z4223 u45 45) u87 87)⟩,⟨⟨Z941,(R Z5562 u45 45),Z941,Z941⟩,⟨(R Z1919 u103 103),Z6909,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u121 Z2937 121),Z4406⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4726 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1235,Z5813,Z1235,Z1235⟩,⟨Z2273,Z7194,Z2273,Z2273⟩,Z3424⟩,⟨⟨(R u65 Z418 65),Z5318,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,Z6262,Z1394,Z1394⟩,⟨Z2635,(R Z7465 u47 47),Z2635,Z2635⟩,Z3827⟩,⟨⟨(R u78 Z689 78),(R Z5460 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1741,(R Z6650 u64 64),Z1741,Z1741⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7753 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z4260⟩,⟨⟨(R u4 Z984 4),(R Z5585 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2003 u47 47),(R Z6958 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z3012 57),(R Z4500 u38 38)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5226 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1299,(R (R Z5836 u45 45) u124 124),Z1299,Z1299⟩,⟨Z2428,Z7267,Z2428,Z2428⟩,Z3550⟩,⟨⟨(R u15 Z506 15),(R Z5354 u38 38),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R Z1469 u31 31) u61 61),Z6382,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2672,(R Z7577 u64 64),Z2672,Z2672⟩,Z3864⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z5498,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R Z1814 u103 103),(R Z6730 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2878,(R (R Z7796 u31 31) u64 64),Z2878,Z2878⟩,(R Z4304 u124 124)⟩,⟨⟨(R u53 Z1036 53),(R (R Z5681 u38 38) u45 45),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2082,Z7011,Z2082,Z2082⟩,(R u121 (R u117 Z3148 117) 121),(R Z4590 u45 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26120 ok26120)
