import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s34669 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139650057429118) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 981902378725490774) (lf 1433647) (lf 1433647)) (node (lf 102762974726246480931749908) (lf 1022435875286089788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958549) (lf 104464342810656) (lf 958549) (lf 958549))) (node (node (lf 11476770955) (lf 125351037140999) (lf 11476770955) (lf 11476770955)) (node (lf 105015642742935) (lf 8486466156383682871372) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 855774098549407756) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067249) (lf 1153035865627951152) (lf 17249067249) (lf 17249067249))) (node (node (lf 810731505810817156) (lf 98967724130350) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 125907840311491) (lf 9372081016405773746266) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584161895) (lf 999903580411117582) (lf 7584161895) (lf 7584161895)) (lf 3473729)) (node (node (lf 2886000675) (lf 138550680387708) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939107644646129676) (lf 1022425977131155478) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 882809990636142614) (lf 7449927727) (lf 7449927727)) (lf 3539313))) (node (node (node (lf 1597579) (lf 131953610063877) (lf 1597579) (lf 1597579)) (node (lf 131404458762415) (lf 1144040761404145766) (lf 131404458762415) (lf 131404458762415)) (node (lf 135804653084887) (lf 1022435875822960708) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783927) (lf 1044923081460252704) (lf 17114783927) (lf 17114783927))) (node (node (lf 96216999387275) (lf 1135024762902249558) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015911211163) (lf 9298239989218691383372) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967054497) (lf 7969876222341210996748) (lf 14967054497) (lf 14967054497)) (node (lf 3293449) (lf 999902477678247996) (lf 3293449) (lf 3293449))) (node (node (lf 14563942553) (lf 8043618181331607306286) (lf 14563942553) (lf 14563942553)) (node (lf 15503777987) (lf 1022407284762116108) (lf 15503777987) (lf 15503777987)) (node (lf 909421) (lf 7674566191972782178324) (lf 909421) (lf 909421)) (lf 3260753)) (node (node (lf 1026919682161262724) (lf 1135019268364009548) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14966939847) (lf 1022435873004388378) (lf 14966939847) (lf 14966939847)) (node (lf 13577312605488510992464) (lf 1153043560464629782) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3441021))) (node (node (node (lf 581639) (lf 1035930177937129530) (lf 581639) (lf 581639)) (node (lf 132503030849705) (lf 1080966172667183162) (lf 132503030849705) (lf 132503030849705)) (node (lf 1777753) (lf 124809066020952) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 972867685640241188) (lf 2056379) (lf 2056379))) (node (node (lf 9731956877) (lf 1144034160575987719) (lf 9731956877) (lf 9731956877)) (node (lf 105015911309487) (lf 1135032458745249876) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876195) (lf 7674521152677973508110) (lf 1876195) (lf 1876195)) (node (lf 3522847) (lf 140753059168360) (lf 3522847) (lf 3522847))) (node (node (lf 10403094669) (lf 1035923578652622894) (lf 10403094669) (lf 10403094669)) (node (lf 14027399367) (lf 1022408384407977998) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 8191237155624174780436) (lf 2056431) (lf 2056431)) (lf 3391835)) (node (node (lf 8486322024707362447494) (lf 1035953270701211748) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12396716465226405969936) (lf 140752723378208) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9445818464107209818288) (lf 1153024869035114522) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 837765197262700590))) (node (node (node (lf 1384581) (lf 981896878013235276) (lf 1384581) (lf 1384581)) (node (lf 12282388643) (lf 9371972912422530613306) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825607806998102042) (lf 1152999579327774732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1720444884832141422) (lf 8560136023695180660784) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10134659219) (lf 1144040757645852679) (lf 10134659219) (lf 10134659219)) (node (lf 5033746499) (lf 9371972927815693402198) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 7674566188674247294990) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 140750776664134) (lf 3408175) (lf 3408175))) (node (node (lf 6375612439) (lf 9298185929530488422446) (lf 6375612439) (lf 6375612439)) (node (lf 14698520779) (lf 1022413882368851988) (lf 14698520779) (lf 14698520779)) (node (lf 893029) (lf 6936696430122569564182) (lf 893029) (lf 893029)) (lf 3506533)) (node (node (lf 11745452171) (lf 1135009372893577274) (lf 11745452171) (lf 11745452171)) (node (lf 6107586627) (lf 1022420481317765168) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 1153011675298037792) (lf 2007267) (lf 2007267)) (lf 117659824857174)))) (node (node (node (node (lf 548875) (lf 112162400936012) (lf 548875) (lf 548875)) (node (lf 11142328842871013457958) (lf 1144031965311123542) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 52232775721031) (lf 140752723607612) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549861) (lf 7674728328156437577760) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624270987) (lf 138546787287045) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974220161190) (lf 8412697194487219961932) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967070935) (lf 6936768482219049484300) (lf 14967070935) (lf 14967070935)) (node (lf 3195139) (lf 1044931877553274928) (lf 3195139) (lf 3195139))) (node (node (lf 100615582834835) (lf 1144013273076580398) (lf 100615582834835) (lf 100615582834835)) (node (lf 1026930679425286276) (lf 9298240002412830916708) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584161865) (lf 1153035863346249742) (lf 7584161865) (lf 7584161865)) (lf 3227973)) (node (node (lf 11476983971) (lf 963872586918969402) (lf 11476983971) (lf 11476983971)) (node (lf 130305886822541) (lf 1022439171270885398) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974511) (lf 882787996511272982) (lf 1974511) (lf 1974511)) (lf 3539315))) (node (node (node (lf 7158066364012550996100) (lf 138550680002684) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015105872015) (lf 918836584202731578) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415255) (lf 140752723673156) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815065) (lf 1153049058693939232) (lf 7986815065) (lf 7986815065))) (node (node (lf 783705509597364358) (lf 1026940570868416602) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9224218816401005428890) (lf 1026938369496236116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248755921) (lf 1153035863212032012) (lf 17248755921) (lf 17248755921)) (node (lf 3260685) (lf 1153049060572987452) (lf 3260685) (lf 3260685))) (node (node (lf 3959644171) (lf 9297996778346138517550) (lf 3959644171) (lf 3959644171)) (node (lf 1646665) (lf 1022425976460066828) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 738671708923527188) (lf 909387) (lf 909387)) (lf 3424597)) (node (node (lf 1324083581831888902) (lf 126455917625428) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1071978771065159878) (lf 1022408385615937568) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 141303419363561) (lf 7674566195271317061658) (lf 141303419363561) (lf 141303419363561)) (lf 3359103))) (node (node (node (lf 1630343) (lf 1135009369605242938) (lf 1630343) (lf 1630343)) (node (lf 131953275027600) (lf 8486466146488078221370) (lf 131953275027600) (lf 131953275027600)) (node (lf 1549287205854937160) (lf 124809468690524) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 14020088513050675216444) (lf 1153024869840420902) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10805715085) (lf 1080989263955099748) (lf 10805715085) (lf 10805715085)) (node (lf 105015844192430) (lf 1144040757645852756) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876069) (lf 8559964868217642598414) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 8191291225207982391364) (lf 3260709) (lf 3260709))) (node (node (lf 12684894357) (lf 8043744282121173909550) (lf 12684894357) (lf 12684894357)) (node (lf 14564270277) (lf 1022425976594284558) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 999880487445692436) (lf 1859755) (lf 1859755)) (lf 3539291)) (node (node (lf 15637749927) (lf 1135033562015170662) (lf 15637749927) (lf 15637749927)) (node (lf 16174948553) (lf 1022425978070679588) (lf 16174948553) (lf 16174948553)) (node (lf 958563) (lf 140750240301082) (lf 958563) (lf 958563)) (lf 981880385204600878))) (node (node (node (lf 1646737) (lf 1080976069815566412) (lf 1646737) (lf 1646737)) (node (lf 103915996881045) (lf 9298239979323086733370) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126021967331803290) (lf 8191020978444014092300) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304358953151) (lf 972881984928546864) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10403111059) (lf 1135039055815114759) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 9298239994716249522262) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 8560009904213916385294) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195187) (lf 999913472794525776) (lf 3195187) (lf 3195187))) (node (node (lf 6375563279) (lf 9371981913024715604014) (lf 6375563279) (lf 6375563279)) (node (lf 1663115) (lf 1022435872601735188) (lf 1663115) (lf 1663115)) (node (lf 16175177957) (lf 720658409925640214) (lf 16175177957) (lf 16175177957)) (lf 3424615)) (node (node (lf 3288686629) (lf 981896881167351884) (lf 3288686629) (lf 3288686629)) (node (lf 14698569923) (lf 1022431476434206768) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 7305703374689027883040) (lf 2023651) (lf 2023651)) (lf 125356406251620)))) (node (node (node (node (lf 1138821) (lf 117659959074902) (lf 1138821) (lf 1138821)) (node (lf 11142328842320922066958) (lf 1135026965079621722) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 103367511432038939215151174) (lf 124808529952848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040503) (lf 8560181050895361425440) (lf 1040503) (lf 1040503))) (node (node (lf 1155085) (lf 139647037456468) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 9371927886321861476428) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 792710506405560332) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 104466221858876) (lf 3482023) (lf 3482023))) (node (node (lf 963853893275631750) (lf 981884786002575406) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 56630687899719) (lf 9372026979807314968678) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789388489) (lf 999877188910809102) (lf 132506789388489) (lf 132506789388489)) (lf 3227975)) (node (node (lf 6778298403) (lf 1080966177230815290) (lf 6778298403) (lf 6778298403)) (node (lf 1062963875027697804) (lf 1022405086678351898) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040911023) (lf 936831192039817238) (lf 16040911023) (lf 16040911023)) (lf 3424633))) (node (node (node (lf 565253) (lf 139650191572999) (lf 565253) (lf 565253)) (node (lf 1450033) (lf 8486421110491804434490) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 1022439174492110918) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693418338862825560) (lf 8191201135623248773156) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 3288473615) (lf 1035947770123173978) (lf 3288473615) (lf 3288473615)) (node (lf 8389107771) (lf 1144031961552699476) (lf 8389107771) (lf 8389107771)) (node (lf 140752388292816) (lf 1153043559793541132) (lf 140752388292816) (lf 140752388292816)) (node (lf 3227925) (lf 999906882167226436) (lf 3227925) (lf 3227925))) (node (node (lf 14698111123) (lf 8412634127599762243630) (lf 14698111123) (lf 14698111123)) (node (lf 7047028807) (lf 1022439170599796748) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 7231916391796985692180) (lf 614443) (lf 614443)) (lf 3424599)) (node (node (lf 127005875314855) (lf 981902378591273046) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978771065127054) (lf 124807321747488) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 141303419347121) (lf 6936768489915630878746) (lf 141303419347121) (lf 141303419347121)) (lf 3473791))) (node (node (node (lf 1188989885118201860) (lf 1144016568389681159) (lf 1188989885118201860) (lf 1188989885118201860)) (node (lf 3959840803) (lf 8412697184591615311930) (lf 3959840803) (lf 3959840803)) (node (lf 1794139) (lf 17181728860) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 999890383050342438) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14027071633) (lf 1144039658134208517) (lf 14027071633) (lf 14027071633)) (node (lf 139650796011694) (lf 8412697199984778100822) (lf 139650796011694) (lf 139650796011694)) (node (lf 107598678076771388835266596) (lf 855768601125404686) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 8560262135479863541828) (lf 3227943) (lf 3227943))) (node (node (lf 103364831690900) (lf 9371909855430677545006) (lf 103364831690900) (lf 103364831690900)) (node (lf 15638143177) (lf 1022439170734014478) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 6493947550754970746902) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3293533)) (node (node (lf 1400875) (lf 1144052855897833596) (lf 1400875) (lf 1400875)) (node (lf 16174948557) (lf 1022420480646676518) (lf 16174948557) (lf 16174948557)) (node (lf 974931) (lf 8191291202118238208026) (lf 974931) (lf 974931)) (lf 1135002772669693998))) (node (node (node (lf 7379454317793767374980) (lf 1144026463994478597) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 846776247694688404) (lf 981896874993287244) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 68725718605909) (lf 1153003977374351372) (lf 68725718605909) (lf 68725718605909)) (node (lf 140204310257855) (lf 140750240481328) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14161240211) (lf 1144046255808168048) (lf 14161240211) (lf 14161240211)) (node (lf 55531042021443) (lf 8855464095949909688410) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394310) (lf 6936768483318561112078) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 999917870841036888) (lf 3391803) (lf 3391803))) (node (node (lf 1288081172219478030) (lf 102266796671034) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 51132727140427) (lf 1022401787874983958) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676941) (lf 7305658333195195957270) (lf 15906676941) (lf 15906676941)) (lf 3457387)) (node (node (lf 4094042125) (lf 1135019268498227276) (lf 4094042125) (lf 4094042125)) (node (lf 48933972369477) (lf 999895880944042032) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056371) (lf 8191147090228696973344) (lf 2056371) (lf 2056371)) (lf 131953476018288)))) (node (node (node (node (lf 1204359) (lf 125356540469348) (lf 1204359) (lf 1204359)) (node (lf 105015240155303) (lf 1135032462637760612) (lf 105015240155303) (lf 105015240155303)) (node (lf 122610110882003) (lf 138003609010270) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 1153035864554209312) (lf 8523800663) (lf 8523800663))) (node (node (lf 918813498284261508) (lf 1026938371845161046) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11585104749883086422042) (lf 9371972922318135263308) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587355) (lf 8191201122429109239820) (lf 17114587355) (lf 17114587355)) (node (lf 3178761) (lf 1153030368875036732) (lf 3178761) (lf 3178761))) (node (node (lf 10805780631) (lf 1144014372588208174) (lf 10805780631) (lf 10805780631)) (node (lf 98531217821732469624815622) (lf 1022398488668962828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 1153049057485979662) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457357)) (node (node (lf 125906229469349) (lf 963882482523619404) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027415695) (lf 1022420479841370138) (lf 14027415695) (lf 14027415695)) (node (lf 1974385) (lf 1153040261929697302) (lf 1974385) (lf 1974385)) (lf 3219847))) (node (node (node (lf 1613957) (lf 981886982274367546) (lf 1613957) (lf 1613957)) (node (lf 401425) (lf 963872580610719802) (lf 401425) (lf 401425)) (node (lf 9076798002144061571222) (lf 1022439175163199568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007675) (lf 7969876235535350530084) (lf 1007675) (lf 1007675))) (node (node (lf 5435957261) (lf 1135026961187028999) (lf 5435957261) (lf 5435957261)) (node (lf 139100906021045) (lf 1135026961187029076) (lf 139100906021045) (lf 139100906021045)) (node (lf 140751985574048) (lf 5903633721598635327502) (lf 140751985574048) (lf 140751985574048)) (node (lf 3162391) (lf 140751985426520) (lf 3162391) (lf 3162391))) (node (node (lf 981886983751221386) (lf 9371864819434403758126) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5973352521) (lf 1022399588314824718) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 972881983049498644) (lf 2056429) (lf 2056429)) (lf 3277145)) (node (node (lf 127005875364007) (lf 1035947773143072858) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271052884082760) (lf 1022435873407041568) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 141303419117745) (lf 8191147086930162090010) (lf 141303419117745) (lf 141303419117745)) (lf 100067236159534))) (node (node (node (lf 1384583) (lf 112155823800327) (lf 1384583) (lf 1384583)) (node (lf 12550840499) (lf 9371927876426256826426) (lf 12550840499) (lf 12550840499)) (node (lf 104576584825608357357961290) (lf 140754334498910) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606910140) (lf 7231970450385677025328) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1812111379) (lf 1080990363466727526) (lf 1812111379) (lf 1812111379)) (node (lf 401441) (lf 9371927891819419615318) (lf 401441) (lf 401441)) (node (lf 9003074085041039229092) (lf 1153006176531857422) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391789) (lf 1153043563551637572) (lf 3391789) (lf 3391789))) (node (node (lf 2214813719) (lf 9298140893534214635566) (lf 2214813719) (lf 2214813719)) (node (lf 6107521091) (lf 1022399588717477908) (lf 6107521091) (lf 6107521091)) (node (lf 7584194637) (lf 8191048005539336503318) (lf 7584194637) (lf 7584194637)) (lf 3375461)) (node (node (lf 3959808043) (lf 981886985562701882) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 124805710577702) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 8560289133987883630618) (lf 679987) (lf 679987)) (lf 102266662068282))) (node (node (node (lf 5033271307) (lf 117656670355540) (lf 5033271307) (lf 5033271307)) (node (lf 9002857884217955877012) (lf 1135019264605585484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1567320846287716436) (lf 7674566187574735667212) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9445881521099197104318) (lf 8191237171017337569328) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1243039678052057092) (lf 1144052852877934716) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 97926090784102505085681668) (lf 9298194960918998990938) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 846754801445732366) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 1044957166320730204) (lf 3522875) (lf 3522875))) (node (node (lf 1319057) (lf 119858982715482) (lf 1319057) (lf 1319057)) (node (lf 44535388872717) (lf 1022413882503069718) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 8191147084731138834454) (lf 7584211047) (lf 7584211047)) (lf 3408241)) (node (node (lf 11068532859376584917004) (lf 126456051843156) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 51132995510293) (lf 140754334122032) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 8191201133424225517600) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 138550545801340))))) (node (node (node (node (node (lf 90119) (lf 102266796286010) (lf 90119) (lf 90119)) (node (lf 26941189349415) (lf 1026938374999277654) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400518164) (lf 124807186972732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566565) (lf 999903581619077152) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624254603) (lf 125353386082388) (lf 13624254603) (lf 13624254603)) (node (lf 135802505322647) (lf 8855401037858544992332) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087639) (lf 7231862344203410636812) (lf 6376087639) (lf 6376087639)) (node (lf 17249050865) (lf 8191327243009885143088) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237015) (lf 1026919682764734510) (lf 1237015) (lf 1237015)) (node (lf 125907840344261) (lf 8855473108646722584676) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274569) (lf 140750240202766) (lf 7047274569) (lf 7047274569)) (lf 3522881)) (node (node (lf 3422871587) (lf 139650192015486) (lf 3422871587) (lf 3422871587)) (node (lf 114912724082829) (lf 1022431474689376278) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 999903580947988502) (lf 8523735087) (lf 8523735087)) (lf 3359091))) (node (node (node (lf 1335443) (lf 131953610236016) (lf 1335443) (lf 1335443)) (node (lf 131403519221903) (lf 1135039059707527280) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881943) (lf 124807723843652) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 140748226527264) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 1144031962022789206) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150620029098) (lf 9372026965513663807564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248805073) (lf 8191237151226128269324) (lf 17248805073) (lf 17248805073)) (node (lf 3326217) (lf 1044938474623041596) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 8412553062806469427246) (lf 1269787) (lf 1269787)) (node (lf 127008023044291) (lf 1022408384273760268) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 8560009907512451268628) (lf 893003) (lf 893003)) (lf 3342673)) (node (node (lf 1026919682362613892) (lf 1144026467618766924) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13624729743) (lf 124804905271322) (lf 13624729743) (lf 13624729743)) (node (lf 13577312605488510992432) (lf 1153049058022850582) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3473789))) (node (node (node (lf 1171591) (lf 1080966174076698682) (lf 1171591) (lf 1171591)) (node (lf 132503030849681) (lf 1135009369000935482) (lf 132503030849681) (lf 132503030849681)) (node (lf 5973401685) (lf 1022439175700070488) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 999889283538714660) (lf 2072701) (lf 2072701))) (node (node (lf 10805715087) (lf 1144034161180262490) (lf 10805715087) (lf 10805715087)) (node (lf 140200551866551) (lf 1144039658134208596) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892579) (lf 7969669057857863204878) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 8560181070686570725444) (lf 3178789) (lf 3178789))) (node (node (lf 12684845205) (lf 1080959575597416494) (lf 12684845205) (lf 12684845205)) (node (lf 14564270279) (lf 1022413881966198798) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 1153029266679037972) (lf 1958091) (lf 1958091)) (lf 3440987)) (node (node (lf 8486322024707295297670) (lf 1080989266974998628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712333) (lf 1022408385884373028) (lf 1712333) (lf 1712333)) (node (lf 9445818464106941382832) (lf 882809990904578074) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 95666437783598))) (node (node (node (lf 1646725) (lf 1026932874152804428) (lf 1646725) (lf 1646725)) (node (lf 12282388627) (lf 8855473085556978401338) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 6051198665889813790732) (lf 122610245066907) (lf 122610245066907)) (node (lf 1720444884832141406) (lf 1153024870511509552) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 10403094675) (lf 1144040758250029158) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 8855473100950141190230) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 7969714093854136991758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 1153043563685855302) (lf 3457327) (lf 3457327))) (node (node (lf 6375612431) (lf 9371972905825460846638) (lf 6375612431) (lf 6375612431)) (node (lf 13758980235) (lf 1022424877485293588) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 855771900197208086) (lf 8389501005) (lf 8389501005)) (lf 3539301)) (node (node (lf 12550758563) (lf 1144016572148334650) (lf 12550758563) (lf 12550758563)) (node (lf 14698602707) (lf 124807321878576) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 6936768493214165762080) (lf 2007251) (lf 2007251)) (lf 117659824873558)))) (node (node (node (node (lf 548883) (lf 112162400952396) (lf 548883) (lf 548883)) (node (lf 91277957880799342247591950) (lf 1026940574022533210) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 52232775720983) (lf 140754334220348) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549813) (lf 882793494069411872) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476885643) (lf 138547391594580) (lf 11476885643) (lf 11476885643)) (node (lf 1107989974220161174) (lf 8486484170782192386124) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827035) (lf 855780695619272716) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 140749300269104) (lf 3260675) (lf 3260675))) (node (node (lf 118209782161559) (lf 837769597926457390) (lf 118209782161559) (lf 118209782161559)) (node (lf 1026932878448541828) (lf 9372026978707803340900) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404901) (lf 8191327224318187470862) (lf 132506789404901) (lf 132506789404901)) (lf 3260741)) (node (node (lf 12013854883) (lf 981886985428484154) (lf 12013854883) (lf 12013854883)) (node (lf 1062963875027697860) (lf 1044959918186889238) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194287) (lf 8560172038198548529174) (lf 16175194287) (lf 16175194287)) (lf 3252619))) (node (node (node (lf 106501) (lf 138550680019068) (lf 106501) (lf 106501)) (node (lf 8781505959783715651750) (lf 7896125300132025040954) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976631447) (lf 1022431477910601798) (lf 122609976631447) (lf 122609976631447)) (node (lf 974953) (lf 855780697229885476) (lf 974953) (lf 974953))) (node (node (lf 1187857) (lf 1035947767908483077) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 1035945568885194836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564335777) (lf 972854491500707852) (lf 14564335777) (lf 14564335777)) (node (lf 3326221) (lf 891820491110137924) (lf 3326221) (lf 3326221))) (node (node (lf 6107127819) (lf 9371783754641110941742) (lf 6107127819) (lf 6107127819)) (node (lf 4899528773) (lf 1022431474018287628) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 1153012774004375572) (lf 909355) (lf 909355)) (lf 3473749)) (node (node (lf 1324114368157466630) (lf 131953475846228) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 999913480043151502) (lf 792721501991600160) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 141303419363505) (lf 720660608948895770) (lf 141303419363505) (lf 141303419363505)) (lf 3383707))) (node (node (node (lf 139271) (lf 1135009369000722439) (lf 139271) (lf 139271)) (node (lf 1080961229026295952) (lf 8855401027962940342330) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564384969) (lf 138003608223836) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050138345532) (lf 140750240399398) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11879456909) (lf 1135032458745249797) (lf 11879456909) (lf 11879456909)) (node (lf 1144019321196298414) (lf 1135039055815114836) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731139018789) (lf 1153003977508569102) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 1153035866970128452) (lf 3309861) (lf 3309861))) (node (node (lf 12684894349) (lf 8412679163596036030510) (lf 12684894349) (lf 12684894349)) (node (lf 15638012101) (lf 1022431474152505358) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 140747421220884) (lf 2056395) (lf 2056395)) (lf 3195229)) (node (node (lf 11879653541) (lf 1144040761269928038) (lf 11879653541) (lf 11879653541)) (node (lf 1974481) (lf 1022435873675477028) (lf 1974481) (lf 1974481)) (node (lf 958547) (lf 7674728324857902694426) (lf 958547) (lf 958547)) (lf 1080959577006932014))) (node (node (node (lf 1384601) (lf 1135019264605519877) (lf 1384601) (lf 1384601)) (node (lf 134702859460773) (lf 9372026955618059157562) (lf 134702859460773) (lf 134702859460773)) (node (lf 1126020317460381850) (lf 7231799293808627335180) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304358887615) (lf 104465416552496) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013723795) (lf 1135039056553410672) (lf 12013723795) (lf 12013723795)) (node (lf 14161600707) (lf 9372026971011221946454) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 1153009475066789902) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277107) (lf 140751447752784) (lf 3277107) (lf 3277107))) (node (node (lf 6375530511) (lf 9298239972726016966702) (lf 6375530511) (lf 6375530511)) (node (lf 14698504387) (lf 124804502618132) (lf 14698504387) (lf 14698504387)) (node (lf 16980517101) (lf 8191075027137100775446) (lf 16980517101) (lf 16980517101)) (lf 3457383)) (node (node (lf 2885984269) (lf 1026932877441138764) (lf 2885984269) (lf 2885984269)) (node (lf 14698569875) (lf 1022435874480783408) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 7674638256163890004000) (lf 2023635) (lf 2023635)) (lf 126455917879398)))) (node (node (node (node (lf 1204357) (lf 119858981978117) (lf 1204357) (lf 1204357)) (node (lf 97318524510375) (lf 1144034164334379098) (lf 97318524510375) (lf 97318524510375)) (node (lf 103367511432038939215151126) (lf 124809066823768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974951) (lf 1153030366995988512) (lf 974951) (lf 974951))) (node (node (lf 9887797105876965343236) (lf 981902375437156438) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11585104750433446281258) (lf 8486529206778466173004) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 2089183) (lf 8191147079233580695564) (lf 2089183) (lf 2089183)) (node (lf 3514795) (lf 140750240579644) (lf 3514795) (lf 3514795))) (node (node (lf 963870386017198214) (lf 1035927981531119662) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 56630687883331) (lf 9372081023002843512934) (lf 56630687883331) (lf 56630687883331)) (node (lf 132506789388457) (lf 140747018567694) (lf 132506789388457) (lf 132506789388457)) (lf 3293511)) (node (node (lf 1315106069256880132) (lf 1135009372759359546) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1062962225558880396) (lf 1022407285701640218) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089199) (lf 8191291199919214952470) (lf 2089199) (lf 2089199)) (lf 3449251))) (node (node (node (lf 1155205) (lf 139650191646846) (lf 1155205) (lf 1155205)) (node (lf 401455) (lf 8855355991966666555450) (lf 401455) (lf 401455)) (node (lf 135804116066455) (lf 1044959921408114758) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 1153024869706203172) (lf 1024123) (lf 1024123))) (node (node (lf 5435957263) (lf 1080983766396960858) (lf 5435957263) (lf 5435957263)) (node (lf 8389107771) (lf 1026940568519524436) (lf 8389107771) (lf 8389107771)) (node (lf 122060287901856) (lf 1153049057351761932) (lf 122060287901856) (lf 122060287901856)) (node (lf 3277077) (lf 140751448555600) (lf 3277077) (lf 3277077))) (node (node (lf 12550627467) (lf 8486421103894734667822) (lf 12550627467) (lf 12550627467)) (node (lf 5436416069) (lf 1044959917515800588) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 1153018271562596372) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178841)) (node (node (lf 100617059360931) (lf 1080981570393604182) (lf 100617059360931) (lf 100617059360931)) (node (lf 1071978770662473870) (lf 1022424878290599968) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419314385) (lf 855780696558796826) (lf 141303419314385) (lf 141303419314385)) (lf 3506559))) (node (node (node (lf 1106053) (lf 1144016568994218042) (lf 1106053) (lf 1106053)) (node (lf 3959840787) (lf 8486484160886587736122) (lf 3959840787) (lf 3959840787)) (node (lf 52233044189259) (lf 17181925468) (lf 52233044189259) (lf 52233044189259)) (node (lf 1153060609606975724) (lf 1153043561538371622) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14027202705) (lf 1144039658604183652) (lf 14027202705) (lf 14027202705)) (node (lf 499761) (lf 8486484176279750525014) (lf 499761) (lf 499761)) (node (lf 134705812644037) (lf 7674539167076483022862) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309863) (lf 1153040265016705092) (lf 3309863) (lf 3309863))) (node (node (lf 103364831690892) (lf 8412697177994545545262) (lf 103364831690892) (lf 103364831690892)) (node (lf 8560262142083443769540) (lf 1044959917650018318) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 855768601662275606) (lf 1941613) (lf 1941613)) (lf 3342685)) (node (node (lf 385067) (lf 918836590779400250) (lf 385067) (lf 385067)) (node (lf 14027432081) (lf 1022424878693253158) (lf 14027432081) (lf 14027432081)) (node (lf 974899) (lf 1153035864151556122) (lf 974899) (lf 974899)) (lf 1144009971790233646))) (node (node (node (lf 1138699) (lf 1144026464464650316) (lf 1138699) (lf 1138699)) (node (lf 1098981675319574692) (lf 1026932871938080844) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725718605901) (lf 6493974566855176880140) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445881521099734106334) (lf 7674728336952530599984) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7748434236364146507923) (lf 1144052852273938437) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55530505183301) (lf 9298185953719744233562) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 792711605917188110) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 140751984623704) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 112162401321036) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 1022405086409916438) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484301) (lf 6936768487716607623190) (lf 16980484301) (lf 16980484301)) (lf 3539307)) (node (node (lf 4093943821) (lf 1144026467752984652) (lf 4093943821) (lf 4093943821)) (node (lf 51133264076869) (lf 1022439173015715888) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 8560081971703559094304) (lf 1859795) (lf 1859795)) (lf 131953475846151)))) (node (node (node (node (lf 1597575) (lf 126456051843077) (lf 1597575) (lf 1597575)) (node (lf 97318524477583) (lf 1144039661892517988) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748167) (lf 17181728958) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 8191327234213792120864) (lf 7986798679) (lf 7986798679))) (node (node (lf 1171471) (lf 1035945571099918422) (lf 1171471) (lf 1171471)) (node (lf 105016045559979) (lf 8855473095452583051340) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114587351) (lf 1153024868095590412) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 936852082760745020) (lf 3211529) (lf 3211529))) (node (node (lf 14563877015) (lf 7527109347266800336942) (lf 14563877015) (lf 14563877015)) (node (lf 14430052551) (lf 1022399588180606988) (lf 14430052551) (lf 14430052551)) (node (lf 1049465172316979368) (lf 5903651739295679725588) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490125)) (node (node (lf 810740302977712260) (lf 1026932877306921036) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14966988999) (lf 124807321698330) (lf 14966988999) (lf 14966988999)) (node (lf 62129856913489) (lf 999881586957320214) (lf 62129856913489) (lf 62129856913489)) (lf 3375485))) (node (node (node (lf 122887) (lf 1035930175722176517) (lf 122887) (lf 122887)) (node (lf 925745) (lf 981886979388637242) (lf 925745) (lf 925745)) (node (lf 9076770979996205891734) (lf 1044959922079203408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 882795693092667428) (lf 2072827) (lf 2072827))) (node (node (lf 3288604689) (lf 1135026961925505114) (lf 3288604689) (lf 3288604689)) (node (lf 16980091067) (lf 1144034160575987796) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 6493929531958414721038) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 122058542137436) (lf 3211543) (lf 3211543))) (node (node (lf 10805797013) (lf 963865983540953134) (lf 10805797013) (lf 10805797013)) (node (lf 7047094345) (lf 1022401787338113038) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 104463537504276) (lf 1941707) (lf 1941707)) (lf 3293529)) (node (node (lf 6715398561535624495238) (lf 1080983769416859738) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1513254010118275088) (lf 124805307924512) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 9445818464107210014928) (lf 1153018271965249562) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 100067236175918))) (node (node (node (lf 1646727) (lf 112159246417996) (lf 1646727) (lf 1646727)) (node (lf 12148170915) (lf 8486529196882861523002) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825608357357961242) (lf 140753058463843) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703804) (lf 7969840213335401267248) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3422724115) (lf 1135033558995271782) (lf 3422724115) (lf 3422724115)) (node (lf 175925887369248) (lf 8486529212276024311894) (lf 175925887369248) (lf 175925887369248)) (node (lf 8707908163813707907236) (lf 6493974567954688507918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457325) (lf 1153049061109858372) (lf 3457325) (lf 3457325))) (node (node (lf 2214813711) (lf 9371927869829187059758) (lf 2214813711) (lf 2214813711)) (node (lf 6107521035) (lf 1022405086275698708) (lf 6107521035) (lf 6107521035)) (node (lf 925805) (lf 8559982887014198624278) (lf 925805) (lf 925805)) (lf 3391845)) (node (node (lf 3154468875) (lf 1026922981836488762) (lf 3154468875) (lf 3154468875)) (node (lf 5839167571) (lf 1044959919260631078) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 1153043560733065242) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 112162266718284))) (node (node (node (lf 5033385995) (lf 117656804573268) (lf 5033385995) (lf 5033385995)) (node (lf 1098981675319459988) (lf 1144026463994544204) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1567320846287716428) (lf 720652912367501324) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 9408965512754617893054) (lf 1153029268558086192) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 151738241949700) (lf 100067639148590) (lf 151738241949700) (lf 151738241949700)) (node (lf 97926681079912863791333380) (lf 9371981937213971415130) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 8191201123528620867598) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 140752387293276) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 125356540854372) (lf 1335331) (lf 1335331)) (node (lf 51132727140365) (lf 1022420479572934678) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523751535) (lf 1153018271696814102) (lf 8523751535) (lf 8523751535)) (lf 3441009)) (node (node (lf 11068532865974057385996) (lf 131953610063956) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 102762974726248130400632900) (lf 124807321976892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 1153024869437767712) (lf 2007157) (lf 2007157)) (lf 139650057355269))))) (node (node (node (node (node (lf 548871) (lf 102266795671559) (lf 548871) (lf 548871)) (node (lf 26941189316623) (lf 1080981570527821910) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 1022439173821022268) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 1044939577892864032) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403045515) (lf 126452897726548) (lf 10403045515) (lf 10403045515)) (node (lf 135801968320663) (lf 9298122895628379537484) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604059) (lf 738667310877016076) (lf 8523604059) (lf 8523604059)) (node (lf 141304291885296) (lf 1153040263674527792) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 5838659603) (lf 1080962878293278766) (lf 5838659603) (lf 5838659603)) (node (lf 918844288368394372) (lf 9298194966416557129828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584161893) (lf 1153029266276384782) (lf 7584161893) (lf 7584161893)) (lf 3547567)) (node (node (lf 3422904355) (lf 918836590645182522) (lf 3422904355) (lf 3422904355)) (node (lf 114912724033677) (lf 1022435872735952918) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 140750240268310) (lf 16175194343) (lf 16175194343)) (lf 3424627))) (node (node (node (lf 1597587) (lf 131953610063879) (lf 1597587) (lf 1597587)) (node (lf 105015105904807) (lf 1144046258962284656) (lf 105015105904807) (lf 105015105904807)) (node (lf 135804250415303) (lf 1022439174357893188) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 8560289137286418513952) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 1144031961552699399) (lf 11745239183) (lf 11745239183)) (node (lf 9224227824150620029082) (lf 9372081008709192351820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14966988961) (lf 1153029266142167052) (lf 14966988961) (lf 14966988961)) (node (lf 3195149) (lf 140750105575484) (lf 3195149) (lf 3195149))) (node (node (lf 3959644179) (lf 8486340039101441851438) (lf 3959644179) (lf 3959644179)) (node (lf 15503909063) (lf 1022413881831981068) (lf 15503909063) (lf 15503909063)) (node (lf 892971) (lf 1153009475469443092) (lf 892971) (lf 892971)) (lf 3375445)) (node (node (lf 1368103) (lf 119858847760468) (lf 1368103) (lf 1368103)) (node (lf 14966939791) (lf 1044959918455324698) (lf 14966939791) (lf 14966939791)) (node (lf 13577312605488510795824) (lf 6493974574551758274586) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3506557))) (node (node (node (lf 1237127) (lf 1080966174210916410) (lf 1237127) (lf 1237127)) (node (lf 97318457376912) (lf 1144016568389894202) (lf 97318457376912) (lf 97318457376912)) (node (lf 5973401673) (lf 1044959922616074328) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675347548) (lf 8191147093527231856678) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11879456911) (lf 1035953267547095140) (lf 11879456911) (lf 11879456911)) (node (lf 140200551866543) (lf 1080990361923141716) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859779) (lf 675618015605342222) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 1153030369411907652) (lf 3195173) (lf 3195173))) (node (node (lf 12684845197) (lf 1135002771931168814) (lf 12684845197) (lf 12684845197)) (node (lf 15638012103) (lf 1022420479036063758) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 1153035863748902932) (lf 1958059) (lf 1958059)) (lf 3473755)) (node (node (lf 11342766245) (lf 1144039661758300260) (lf 11342766245) (lf 11342766245)) (node (lf 16174948557) (lf 1022420480512458788) (lf 16174948557) (lf 16174948557)) (node (lf 9445818463007429755056) (lf 104463940157466) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 95666572001326))) (node (node (node (lf 1253521) (lf 1026932871938015239) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 9298194943326812946490) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331868874) (lf 7231790286609372577804) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1720444884832075870) (lf 882809992380973104) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 12013707411) (lf 1135039055815114757) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 9298194958719975735382) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 720654011879129102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522863) (lf 1153049061244076102) (lf 3522863) (lf 3522863))) (node (node (lf 1812127759) (lf 8855473078959908634670) (lf 1812127759) (lf 1812127759)) (node (lf 1663171) (lf 1022425976996937748) (lf 1663171) (lf 1663171)) (node (lf 1024109) (lf 7674566193072293806102) (lf 1024109) (lf 1024109)) (lf 3359079)) (node (node (lf 12550758539) (lf 112162400534604) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 1022424879364341808) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 855780696961450016) (lf 2007219) (lf 2007219)) (lf 119858848112730)))) (node (node (node (node (lf 548899) (lf 12214902868) (lf 548899) (lf 548899)) (node (lf 11142328842871013457934) (lf 1035947773277290586) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 48934106488855) (lf 124807724646468) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 8560172043696106668064) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624369291) (lf 138547525812308) (lf 13624369291) (lf 13624369291)) (node (lf 1107986125593821334) (lf 8855419052257054507084) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17114587355) (lf 7231916387398939181068) (lf 17114587355) (lf 17114587355)) (node (lf 3293443) (lf 1153043562209460272) (lf 3293443) (lf 3293443))) (node (node (lf 118209782145171) (lf 100067235758126) (lf 118209782145171) (lf 118209782145171)) (node (lf 1026932878649892996) (lf 9372081021903331885156) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404873) (lf 8560262105793049591822) (lf 132506789404873) (lf 132506789404873)) (lf 3342661)) (node (node (lf 8338730055520019054755) (lf 1026922981702271034) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 936861435992506508) (lf 140752723296278) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718439) (lf 1153029266813255702) (lf 17114718439) (lf 17114718439)) (lf 3375481))) (node (node (node (lf 172037) (lf 139650191572997) (lf 172037) (lf 172037)) (node (lf 8781442908838841073806) (lf 8043699252721969889338) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 118211661586583) (lf 1022435875957178438) (lf 118211661586583) (lf 118211661586583)) (node (lf 974937) (lf 1153018272636338212) (lf 974937) (lf 974937))) (node (node (lf 1140973581) (lf 1035947769988956250) (lf 1140973581) (lf 1140973581)) (node (lf 1548349) (lf 1080981565829988436) (lf 1548349) (lf 1548349)) (node (lf 17248755873) (lf 999876089399181324) (lf 17248755873) (lf 17248755873)) (node (lf 3178773) (lf 972885284402954308) (lf 3178773) (lf 3178773))) (node (node (lf 6107389979) (lf 918829987132964910) (lf 6107389979) (lf 6107389979)) (node (lf 5436416071) (lf 1022435872064864268) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 6936768486617095995412) (lf 811083) (lf 811083)) (lf 3490133)) (node (node (lf 1324114368627269638) (lf 138550545711188) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1071971074081079438) (lf 1022413883174158368) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 141303419347177) (lf 8191075029336124031002) (lf 141303419347177) (lf 141303419347177)) (lf 3408255))) (node (node (node (lf 598023) (lf 1135009369739460666) (lf 598023) (lf 598023)) (node (lf 131953274978448) (lf 9298122885732774887482) (lf 131953274978448) (lf 131953274978448)) (node (lf 14564384921) (lf 127558583386204) (lf 14564384921) (lf 14564384921)) (node (lf 114852565098911132447113276) (lf 1153035864956862502) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14026940557) (lf 1135032459349426276) (lf 14026940557) (lf 14026940557)) (node (lf 139650796044470) (lf 1144046255204073556) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280644) (lf 5903651735997144842254) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162407) (lf 972885277826285636) (lf 3162407) (lf 3162407))) (node (node (lf 12684796045) (lf 8855401021365870575662) (lf 12684796045) (lf 12684796045)) (node (lf 14564335817) (lf 1022435872199081998) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 1153049057888632852) (lf 2056363) (lf 2056363)) (lf 3244381)) (node (node (lf 15637749925) (lf 1135039059573309552) (lf 15637749925) (lf 15637749925)) (node (lf 1712273) (lf 124805576359972) (lf 1712273) (lf 1712273)) (node (lf 958515) (lf 1153029267081691162) (lf 958515) (lf 958515)) (lf 1080959577141149742))) (node (node (node (lf 1646745) (lf 1135019264605519879) (lf 1646745) (lf 1646745)) (node (lf 134702859460757) (lf 9372080998813587701818) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956382669815962) (lf 7674521151578461880332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358756543) (lf 999903582692818992) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14161207443) (lf 1144046255673950320) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 9372081014206750490710) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 1153011674090078222) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309875) (lf 1153043564356943952) (lf 3309875) (lf 3309875))) (node (node (lf 1288081172622163982) (lf 9372026949020989390894) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 14698504331) (lf 1022439171136667668) (lf 14698504331) (lf 14698504331)) (node (lf 16175177933) (lf 8560009908611962896406) (lf 16175177933) (lf 16175177933)) (lf 3359083)) (node (node (lf 4094042149) (lf 1035940076695896140) (lf 4094042149) (lf 4094042149)) (node (lf 981902380672499858) (lf 96763667775536) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023603) (lf 7969786161343779700768) (lf 2023603) (lf 2023603)) (lf 126455917895782)))) (node (node (node (node (lf 1597573) (lf 119858982330458) (lf 1597573) (lf 1597573)) (node (lf 105015240155307) (lf 1035953270835429476) (lf 105015240155307) (lf 105015240155307)) (node (lf 103367511405016791359471638) (lf 15235268700) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974935) (lf 936836689597956128) (lf 974935) (lf 974935))) (node (node (lf 13758472331) (lf 981902375571374166) (lf 13758472331) (lf 13758472331)) (node (lf 11585104750433446281242) (lf 8855464088253328293964) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14967070935) (lf 1153018271025725452) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 882808887232200764) (lf 3547567) (lf 3547567))) (node (node (lf 963870385950048390) (lf 1080963977804906542) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12027664485213765386246) (lf 9372081028500401651824) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080992019110461640) (lf 8560289127390813863950) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375437)) (node (node (lf 99517145063587) (lf 1144016572014116922) (lf 99517145063587) (lf 99517145063587)) (node (lf 1062963875027648652) (lf 792718203456716826) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718383) (lf 1153035863883120662) (lf 17114718383) (lf 17114718383)) (lf 3473785))) (node (node (node (lf 1220741) (lf 102263507550266) (lf 1220741) (lf 1220741)) (node (lf 7583703087) (lf 9298077849736501100602) (lf 7583703087) (lf 7583703087)) (node (lf 9076798002144061571270) (lf 1022435876628267088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 140750240383012) (lf 1040507) (lf 1040507))) (node (node (lf 2214731789) (lf 1135026961187028997) (lf 2214731789) (lf 2214731789)) (node (lf 1024061) (lf 1035947767908483156) (lf 1024061) (lf 1024061)) (node (lf 140752388292768) (lf 1153002877996924942) (lf 140752388292768) (lf 140752388292768)) (node (lf 3293461) (lf 118760007237720) (lf 3293461) (lf 3293461))) (node (node (lf 14698111115) (lf 8855355985369596788782) (lf 14698111115) (lf 14698111115)) (node (lf 5973286981) (lf 140752723214348) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 1153024868632461332) (lf 1958125) (lf 1958125)) (lf 3211609)) (node (node (lf 127005338427555) (lf 1144031965176905814) (lf 127005338427555) (lf 127005338427555)) (node (lf 1712209) (lf 1022425977802244128) (lf 1712209) (lf 1712209)) (node (lf 141303419314353) (lf 7674638252865355120666) (lf 141303419314353) (lf 141303419314353)) (lf 3539327))) (node (node (node (lf 1187975) (lf 112155823800325) (lf 1187975) (lf 1187975)) (node (lf 1378133375235407890) (lf 8855419042361449857082) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 52233044189211) (lf 1044959923018727518) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445872513900345131196) (lf 1153049059096592422) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1204243) (lf 1144039658134208519) (lf 1204243) (lf 1204243)) (node (lf 499745) (lf 8855419057754612645974) (lf 499745) (lf 499745)) (node (lf 128108474179749) (lf 693632414114856974) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326247) (lf 999906875724759108) (lf 3326247) (lf 3326247))) (node (node (lf 103364428988556) (lf 8486484154289517969454) (lf 103364428988556) (lf 103364428988556)) (node (lf 1663051) (lf 140752723230734) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 7674539171474529533974) (lf 7584194661) (lf 7584194661)) (lf 3318163)) (node (node (lf 483371) (lf 102266795884602) (lf 483371) (lf 483371)) (node (lf 16174948553) (lf 1022425978204897318) (lf 16174948553) (lf 16174948553)) (node (lf 811091) (lf 999883785980575770) (lf 811091) (lf 811091)) (lf 1144009971924451374))) (node (node (node (lf 1006739467) (lf 1144026463994478599) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675319574676) (lf 1035940071327039564) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 68725718556749) (lf 6936696424625011425292) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445881521099734106302) (lf 7969876242132420296752) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1220629) (lf 1144052852743716988) (lf 1220629) (lf 1220629)) (node (lf 55531042054213) (lf 9371972930014716657754) (lf 55531042054213) (lf 55531042054213)) (node (lf 8781695141208057757862) (lf 8191147080333092323342) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473723) (lf 1153043564893814872) (lf 3473723) (lf 3473723))) (node (node (lf 270353) (lf 12215287892) (lf 270353) (lf 270353)) (node (lf 51132458688525) (lf 1022407285433204758) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399366860) (lf 855780696290361366) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3285391)) (node (node (lf 11068316686594471133196) (lf 119858981978196) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 51133264076821) (lf 1044959919931719728) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 1153018272367902752) (lf 1859763) (lf 1859763)) (lf 131953476034672)))) (node (node (node (node (lf 1204363) (lf 126456052097126) (lf 1204363) (lf 1204363)) (node (lf 131403519221927) (lf 1080990366620844134) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311441748119) (lf 1022425980218163268) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 1153040262600785952) (lf 17114783975) (lf 17114783975))) (node (node (lf 3154255887) (lf 1080981567373705302) (lf 3154255887) (lf 3154255887)) (node (lf 105016045559963) (lf 9298194953222417596492) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967054545) (lf 882809989965053964) (lf 14967054545) (lf 14967054545)) (node (lf 3227913) (lf 1153035866433257532) (lf 3227913) (lf 3227913))) (node (node (lf 10805780629) (lf 837765193840148526) (lf 10805780629) (lf 10805780629)) (node (lf 15503794375) (lf 1022401787203895308) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110232232) (lf 855768601528057876) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3211601)) (node (node (lf 1026913085091496068) (lf 1035940076561678412) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027382927) (lf 1022424877887946778) (lf 14027382927) (lf 14027382927)) (node (lf 62129856716849) (lf 140747555438614) (lf 62129856716849) (lf 62129856716849)) (lf 3391869))) (node (node (node (lf 188423) (lf 1035930177802911802) (lf 188423) (lf 188423)) (node (lf 7583703057) (lf 1026922976333430842) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061472918) (lf 140752723771472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089211) (lf 8191237164420267802660) (lf 2089211) (lf 2089211))) (node (node (lf 5436088337) (lf 1144034160575987717) (lf 5436088337) (lf 5436088337)) (node (lf 16980091061) (lf 1035953265466703956) (lf 16980091061) (lf 16980091061)) (node (lf 843875) (lf 6936651389728249266190) (lf 843875) (lf 843875)) (node (lf 3359007) (lf 17181425756) (lf 3359007) (lf 3359007))) (node (node (lf 10805797005) (lf 981880382318870574) (lf 10805797005) (lf 10805797005)) (node (lf 7047159881) (lf 1022405085873045518) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 999903580813770772) (lf 1941675) (lf 1941675)) (lf 3342681)) (node (node (lf 8486285992611741450374) (lf 1135026964945403994) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12396716465226405969936) (lf 1022439171941974048) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9445818464107210014896) (lf 855787293628661786) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 837765197128482862))) (node (node (node (lf 1187973) (lf 963882479369502796) (lf 1187973) (lf 1187973)) (node (lf 12148170899) (lf 8855464078357723643962) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608357357895706) (lf 140753059471464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 846773493143404592) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 1144040757645852677) (lf 1812127763) (lf 1812127763)) (node (lf 1597507) (lf 8855464093750886432854) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 6936696425724523053070) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 1153035867104346182) (lf 3522861) (lf 3522861))) (node (node (lf 6375612443) (lf 8486529190285791756334) (lf 6375612443) (lf 6375612443)) (node (lf 1679563) (lf 1022407285298987028) (lf 1679563) (lf 1679563)) (node (lf 8389501029) (lf 1153006177068728342) (lf 8389501029) (lf 8389501029)) (lf 3424613)) (node (node (lf 11745452195) (lf 1035930181091246138) (lf 11745452195) (lf 11745452195)) (node (lf 6107603027) (lf 140752723427366) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 1153049058291286042) (lf 2023669) (lf 2023669)) (lf 12080685140))) (node (node (node (lf 9597722763) (lf 119855827861588) (lf 9597722763) (lf 9597722763)) (node (lf 105015642841239) (lf 8043744298613848326220) (lf 105015642841239) (lf 105015642841239)) (node (lf 1567320846287667276) (lf 8560009903114404757516) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 141304359002353) (lf 1153030368069730352) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12147925139) (lf 837768498414829614) (lf 12147925139) (lf 12147925139)) (node (lf 97926681115941660810297348) (lf 9298239996915272777818) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 1153024868229808142) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375425) (lf 140753058463836) (lf 3375425) (lf 3375425))) (node (node (lf 2617548835) (lf 126456052482150) (lf 2617548835) (lf 2617548835)) (node (lf 51132458639373) (lf 124807321665558) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 8191201127926667378710) (lf 7584210991) (lf 7584210991)) (lf 3457393)) (node (node (lf 11068532865973654683660) (lf 138550679928916) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 102762974726248130400632852) (lf 1022424880169648188) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1024117) (lf 936853186835775520) (lf 1024117) (lf 1024117)) (lf 139650057412734))))) (node (node (node (node (node (lf 155659) (lf 102266796302394) (lf 155659) (lf 155659)) (node (lf 11142049619144025096206) (lf 1135024766056366166) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 48934106587207) (lf 1044959920737026108) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564565) (lf 140750240350240) (lf 7852564565) (lf 7852564565))) (node (node (lf 11476787339) (lf 131950321729620) (lf 11476787339) (lf 11476787339)) (node (lf 855784546461073558) (lf 9371909871923351961676) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523604055) (lf 1153011673955860492) (lf 8523604055) (lf 8523604055)) (node (lf 3162371) (lf 999895880608481328) (lf 3162371) (lf 3162371))) (node (node (lf 1252047976952643590) (lf 1135006073821823022) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8412634141899923931268) (lf 9371981942711529554020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258185) (lf 1153030365788028942) (lf 7047258185) (lf 7047258185)) (lf 3195205)) (node (node (lf 11208532131) (lf 102266661666874) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323533) (lf 124804636835862) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114734831) (lf 7674728322658879438870) (lf 17114734831) (lf 17114734831)) (lf 3473779))) (node (node (node (lf 1597603) (lf 131953610252400) (lf 1597603) (lf 1597603)) (node (lf 105015105904783) (lf 1144052856032051324) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311441649815) (lf 1044959921273897028) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 1153043561135718432) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 1144031962157006934) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150619963546) (lf 981902372551442516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248805025) (lf 8191291194421656813580) (lf 17248805025) (lf 17248805025)) (node (lf 3244301) (lf 1153043563014766652) (lf 3244301) (lf 3244301))) (node (node (lf 6107127827) (lf 8855274920576303972398) (lf 6107127827) (lf 6107127827)) (node (lf 8486466154191170060422) (lf 1022424876948422668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 7231862348601457147924) (lf 909411) (lf 909411)) (lf 3391829)) (node (node (lf 56628003266595) (lf 125356405981268) (lf 56628003266595) (lf 56628003266595)) (node (lf 14966907023) (lf 1022407286104293408) (lf 14966907023) (lf 14966907023)) (node (lf 13577312604388730732592) (lf 855771900465643546) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3539325))) (node (node (node (lf 1368199) (lf 1135009369000722437) (lf 1368199) (lf 1368199)) (node (lf 131953275027624) (lf 8043744288718243676218) (lf 131953275027624) (lf 131953275027624)) (node (lf 5973385289) (lf 140752723837016) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050675347516) (lf 1153018272770555942) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14026940559) (lf 1035953267681312868) (lf 14026940559) (lf 14026940559)) (node (lf 140200551833775) (lf 1135033558256894036) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859747) (lf 8191029986742780477454) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 7969930296323065118788) (lf 3227941) (lf 3227941))) (node (node (lf 10805747853) (lf 1144009971320127534) (lf 10805747853) (lf 10805747853)) (node (lf 14027399365) (lf 1022424877082640398) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 1153040261795479572) (lf 1859787) (lf 1859787)) (lf 3490139)) (node (node (lf 11879653543) (lf 1080990366486626406) (lf 11879653543) (lf 11879653543)) (node (lf 1712329) (lf 1022424878559035428) (lf 1712329) (lf 1712329)) (node (lf 974965) (lf 999903581216423962) (lf 974965) (lf 974965)) (lf 963865986829303854))) (node (node (node (lf 1384593) (lf 1035940073541779532) (lf 1384593) (lf 1384593)) (node (lf 12550824083) (lf 9371981919621785370682) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967331868826) (lf 7969660049559096819724) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14093884496544902529118) (lf 936853187909517360) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161191059) (lf 1135039056419192944) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 9371981935014948159574) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 8191075022739054264334) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162419) (lf 972891874896052304) (lf 3162419) (lf 3162419))) (node (node (lf 6375563287) (lf 9298194936729743179822) (lf 6375563287) (lf 6375563287)) (node (lf 1794251) (lf 1022431474555158548) (lf 1794251) (lf 1794251)) (node (lf 893005) (lf 7969714098252183502870) (lf 893005) (lf 893005)) (lf 3408231)) (node (node (lf 837765199679471754) (lf 963882482657837132) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134419) (lf 1022425978875985968) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 7231916398394055458848) (lf 2056439) (lf 2056439)) (lf 119858848129114)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214919252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328842871013425166) (lf 1080983769551077466) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 52232641372183) (lf 124807858864198) (lf 52232641372183) (lf 52232641372183)) (node (lf 138554908639412) (lf 1153029267484344352) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 7453250302387237781643) (lf 139646903238740) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220062870) (lf 9298140910026889052236) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827031) (lf 7674638245168773726220) (lf 1827031) (lf 1827031)) (node (lf 3416479) (lf 1153049059767681072) (lf 3416479) (lf 3416479))) (node (node (lf 819738705199775878) (lf 963870387493060654) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1630279) (lf 9298240003512342544486) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 1153040261392826382) (lf 132506789404841) (lf 132506789404841)) (lf 3162439)) (node (node (lf 1351717) (lf 1035930180957028410) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 140754333909014) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 1153030366324899862) (lf 1958119) (lf 1958119)) (lf 3408249))) (node (node (node (lf 303109) (lf 139650191630462) (lf 303109) (lf 303109)) (node (lf 8781505959233624260750) (lf 8412634134196832010298) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976533143) (lf 124807858061382) (lf 122609976533143) (lf 122609976533143)) (node (lf 860249) (lf 855787294299750436) (lf 860249) (lf 860249))) (node (node (lf 2214731791) (lf 1035947767908483079) (lf 2214731791) (lf 2214731791)) (node (lf 499771) (lf 1135024762163740756) (lf 499771) (lf 499771)) (node (lf 17248690337) (lf 140746884349964) (lf 17248690337) (lf 17248690337)) (node (lf 3195157) (lf 107764890959940) (lf 3195157) (lf 3195157))) (node (node (lf 12550627475) (lf 7896125293534955274286) (lf 12550627475) (lf 12550627475)) (node (lf 5973286983) (lf 124803965747212) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 855780696156143636) (lf 811051) (lf 811051)) (lf 3359063)) (node (node (lf 100617059377319) (lf 139650057355348) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071978771065159822) (lf 1022420480244023328) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 141303419347153) (lf 1153009475872096282) (lf 141303419347153) (lf 141303419347153)) (lf 3441023))) (node (node (node (lf 598033) (lf 1144016568860000314) (lf 598033) (lf 598033)) (node (lf 1466419) (lf 9371909862027747311674) (lf 1466419) (lf 1466419)) (node (lf 119311374549144) (lf 17180680284) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304224653501) (lf 1153040263003439142) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11879587985) (lf 1135032459483644004) (lf 11879587985) (lf 11879587985)) (node (lf 139650796044462) (lf 1144052852273938516) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280612) (lf 6493947546356924235790) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211559) (lf 8191327254005001420868) (lf 3211559) (lf 3211559))) (node (node (lf 87971266199692) (lf 9298122879135705120814) (lf 87971266199692) (lf 87971266199692)) (node (lf 15638077641) (lf 124804099964942) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 5903651740395191353366) (lf 1663147) (lf 1663147)) (lf 3277149)) (node (node (lf 15637815465) (lf 1144046258828066928) (lf 15637815465) (lf 15637815465)) (node (lf 14027432137) (lf 140752723410980) (lf 14027432137) (lf 14027432137)) (node (lf 974947) (lf 7674737332057157451802) (lf 974947) (lf 974947)) (lf 1135002772535476270))) (node (node (node (lf 1646761) (lf 1135019265344110668) (lf 1646761) (lf 1646761)) (node (lf 134702322458773) (lf 963882476215369804) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133398294605) (lf 675616916093714444) (lf 51133398294605) (lf 51133398294605)) (node (lf 140204310388927) (lf 1044939578966605872) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013756563) (lf 1144046255204073479) (lf 12013756563) (lf 12013756563)) (node (lf 46734412128323) (lf 8486529214475047567450) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805189808295) (lf 1153012773601722382) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 1153049061915164752) (lf 3359035) (lf 3359035))) (node (node (lf 1288081172622131214) (lf 9372080992216517935150) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 1679437) (lf 1044959918052671508) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 1153009475603660822) (lf 16980484325) (lf 16980484325)) (lf 3391851)) (node (node (lf 3288637453) (lf 1080976072969683020) (lf 3288637453) (lf 3288637453)) (node (lf 51133264076883) (lf 124806381666352) (lf 51133264076883) (lf 51133264076883)) (node (lf 2056419) (lf 792721501521838112) (lf 2056419) (lf 2056419)) (lf 131953475846149)))) (node (node (node (node (lf 1138823) (lf 119858981978119) (lf 1138823) (lf 1138823)) (node (lf 97318524510351) (lf 1080989267109216356) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038389123694614) (lf 124809469476958) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800679) (lf 8560226086891635212320) (lf 8523800679) (lf 8523800679))) (node (node (lf 13758505101) (lf 1026938369496236039) (lf 13758505101) (lf 13758505101)) (node (lf 11585104750433446215706) (lf 9298185946023162839116) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140202699612375) (lf 855787292689137676) (lf 140202699612375) (lf 140202699612375)) (node (lf 3383707) (lf 1153029269363392572) (lf 3383707) (lf 3383707))) (node (node (lf 10268893333) (lf 1135007173333450798) (lf 10268893333) (lf 10268893333)) (node (lf 12027736542807803314182) (lf 1022395190134030348) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110461608) (lf 1153043559927758862) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440973)) (node (node (lf 125906229436579) (lf 112162266316876) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966989003) (lf 1022413882771505178) (lf 14966989003) (lf 14966989003)) (node (lf 1958063) (lf 8191327228716233981974) (lf 1958063) (lf 1958063)) (lf 3187075))) (node (node (node (lf 1351813) (lf 963872583764852794) (lf 1351813) (lf 1351813)) (node (lf 7583703087) (lf 9371864826031473524794) (lf 7583703087) (lf 7583703087)) (node (lf 8191327264458147414166) (lf 124808529150032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007707) (lf 7674728330355460833316) (lf 1007707) (lf 1007707))) (node (node (lf 3288473613) (lf 1135026961791287386) (lf 3288473613) (lf 3288473613)) (node (lf 12685107381) (lf 1080983764853276756) (lf 12685107381) (lf 12685107381)) (node (lf 140752388227232) (lf 5682272792713718054926) (lf 140752388227232) (lf 140752388227232)) (node (lf 3326229) (lf 999917877283504216) (lf 3326229) (lf 3326229))) (node (node (lf 14698373275) (lf 9298077843139431333934) (lf 14698373275) (lf 14698373275)) (node (lf 7047028805) (lf 1022398488803180558) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 882809990501924884) (lf 1941731) (lf 1941731)) (lf 3227993)) (node (node (lf 127005875298467) (lf 1026940573888315482) (lf 127005875298467) (lf 127005875298467)) (node (lf 62127843418129) (lf 1022431475360464928) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789224625) (lf 792718202986954778) (lf 132506789224625) (lf 132506789224625)) (lf 98967724531758))) (node (node (node (lf 1253511) (lf 112159112200268) (lf 1253511) (lf 1253511)) (node (lf 12282405043) (lf 9298140900131284402234) (lf 12282405043) (lf 12282405043)) (node (lf 51133398212635) (lf 140752723886174) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975676) (lf 855787295105056816) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1543675923) (lf 1144039658738401380) (lf 1543675923) (lf 1543675923)) (node (lf 4094042145) (lf 9298140915524447191126) (lf 4094042145) (lf 4094042145)) (node (lf 9003074085041039229124) (lf 8191048001141289992206) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375405) (lf 140750642446404) (lf 3375405) (lf 3375405))) (node (node (lf 103364831641740) (lf 8855419035764380090414) (lf 103364831641740) (lf 103364831641740)) (node (lf 6107537483) (lf 140754333843470) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 693636812161368086) (lf 8389533805) (lf 8389533805)) (lf 3514795)) (node (node (lf 3154468899) (lf 963872587053187130) (lf 3154468899) (lf 3154468899)) (node (lf 16174948497) (lf 1022435873809694758) (lf 16174948497) (lf 16174948497)) (node (lf 811059) (lf 140747823874074) (lf 811059) (lf 811059)) (lf 12215287941))) (node (node (node (lf 1812045835) (lf 1144026464598868044) (lf 1812045835) (lf 1812045835)) (node (lf 1098977826827436180) (lf 1080976068271833164) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1567303803656110156) (lf 7231844329804901122060) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 9445881521099733975230) (lf 882802290162434096) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 151734014066692) (lf 1144052852273938439) (lf 151734014066692) (lf 151734014066692)) (node (lf 55531042086981) (lf 8855473103149164445786) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 1153018271159943182) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506491) (lf 1153049062452035672) (lf 3506491) (lf 3506491))) (node (node (lf 1319065) (lf 117659959459926) (lf 1319065) (lf 1319065)) (node (lf 51132727140421) (lf 1022408384944848918) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 792716003963699222) (lf 1957999) (lf 1957999)) (lf 3375473)) (node (node (lf 11068532865974057386020) (lf 125356540198996) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 48933972254741) (lf 140752723509296) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 855787294031314976) (lf 1728691) (lf 1728691)) (lf 138550545784956)))) (node (node (node (node (lf 1335435) (lf 126456051843079) (lf 1335435) (lf 1335435)) (node (lf 105015240155279) (lf 1135033562149388390) (lf 105015240155279) (lf 105015240155279)) (node (lf 122610110881991) (lf 1022431477776384068) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 999887084515459104) (lf 17114783959) (lf 17114783959))) (node (node (lf 3154239499) (lf 1135024762768031830) (lf 3154239499) (lf 3154239499)) (node (lf 105015911276699) (lf 9371981929517390020684) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248805081) (lf 140750240186380) (lf 17248805081) (lf 17248805081)) (node (lf 3260681) (lf 1153040264479834172) (lf 3260681) (lf 3260681))) (node (node (lf 14563877013) (lf 7896044228741662457902) (lf 14563877013) (lf 14563877013)) (node (lf 14430036163) (lf 1022405085738827788) (lf 14430036163) (lf 14430036163)) (node (lf 1080992018976014504) (lf 6493974571253223391252) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3244369)) (node (node (lf 8412526037914533249156) (lf 1080976072835465292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966988943) (lf 1022431474957811738) (lf 14966988943) (lf 14966988943)) (node (lf 62129454063665) (lf 8560289131788860375062) (lf 62129454063665) (lf 62129454063665)) (lf 3416479))) (node (node (node (lf 319495) (lf 1035930175722176519) (lf 319495) (lf 319495)) (node (lf 7583703057) (lf 1035930175722389562) (lf 7583703057) (lf 7583703057)) (node (lf 9076798001593970114710) (lf 140754334384208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056411) (lf 936838888621211684) (lf 2056411) (lf 2056411))) (node (node (lf 5436219409) (lf 1144034161046044762) (lf 5436219409) (lf 5436219409)) (node (lf 138551150198964) (lf 1080989262411497556) (lf 138551150198964) (lf 138551150198964)) (node (lf 811075) (lf 855766402102116366) (lf 811075) (lf 811075)) (node (lf 3490079) (lf 140752388079710) (lf 3490079) (lf 3490079))) (node (node (lf 12684894363) (lf 1026916379263664174) (lf 12684894363) (lf 12684894363)) (node (lf 13490512069) (lf 1022407284896333838) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 140750240251924) (lf 1958115) (lf 1958115)) (lf 3359067)) (node (node (lf 8486322021408760414342) (lf 1144034164200161370) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1513271052884049936) (lf 1044959918857977888) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 8892402629997261095088) (lf 846761398515499034) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 837765192095219719))) (node (node (node (lf 1253509) (lf 963882479503720524) (lf 1253509) (lf 1253509)) (node (lf 12550856883) (lf 9298185936127558189114) (lf 12550856883) (lf 12550856883)) (node (lf 104576584816600607743361050) (lf 140754334580840) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529118) (lf 8191201142220318539824) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3422773267) (lf 1144040758115811430) (lf 3422773267) (lf 3422773267)) (node (lf 4765294659) (lf 9298185951520720978006) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 855771899660337166) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359023) (lf 999907975236386886) (lf 3359023) (lf 3359023))) (node (node (lf 2214780943) (lf 8855464071760653877294) (lf 2214780943) (lf 2214780943)) (node (lf 13758980291) (lf 1022408384810631188) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 6493974572352735019030) (lf 7315693645) (lf 7315693645)) (lf 3457381)) (node (node (lf 12550791339) (lf 1080966177365033018) (lf 12550791339) (lf 12550791339)) (node (lf 6107619411) (lf 846773493613166640) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 6493992592248802672672) (lf 2056437) (lf 2056437)) (lf 12080283655))) (node (node (node (lf 10403029131) (lf 125353251864660) (lf 10403029131) (lf 10403029131)) (node (lf 100617327796375) (lf 8412679180088710447180) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1153009474932572172) (lf 1826911) (lf 1826911)) (node (lf 17249067261) (lf 936845485690978352) (lf 17249067261) (lf 17249067261))) (node (node (lf 12147957909) (lf 918833291707645998) (lf 12147957909) (lf 12147957909)) (node (lf 97926681115943860034904068) (lf 9372026973210245202010) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7047274597) (lf 104463134851086) (lf 7047274597) (lf 7047274597)) (node (lf 3408193) (lf 1153049062854688862) (lf 3408193) (lf 3408193))) (node (node (lf 3422855203) (lf 131953610621040) (lf 3422855203) (lf 3422855203)) (node (lf 100344827939109294114947140) (lf 1022424877619511318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 1153024868766679062) (lf 8523735143) (lf 8523735143)) (lf 3482023)) (node (node (lf 11068532865974057336844) (lf 139650191573076) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 102762974708232082422267924) (lf 1022431477239513148) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958565) (lf 972881983854805024) (lf 958565) (lf 958565)) (lf 139650057355271))))))
set_option maxRecDepth 524288 in
private def p34669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132c76a502d80420da481650598b12415e1ae83ae9b5736ac6b4816519c941562c49053878a1702828cf0b0eb1413e301904d83b2160c377c6330ddd412e301855d0c8f18cc32346db8efe1b6a824c03300723fc61e883948dbf3fc436f50478b120f2c1d846498c661922822c589079617027b6c3df0902116a377c6471eda1bba7dbc4810cbd3aae3198fb70c8d106e20d85f89b033ab4755840d1b013df61198f7ca0873dac37a50418f561b7a81fc589079616ea81ec05d00c2091281dc58509e51d7e3bf875ea07318f4320821f059d40de2bf84e48d3b1e2c34e8050a06b0efc80ed01d00a140ce301855d097609dc13a818f055a133c32390318eba1e4c3d0502f843206f235cc7970d711a7e34f80508d5f1e64357502d864e0eca815c3d700e11e163c987850bb51cde3c58736a053185c2bf83af075a11fc18786671f421392813c46f1549409638e86a58f321a92811c2cf0511408609080cf00e1407e06880708d3f1a7c07c87750d6509ee028827b0e71407634e878b0e3d1b1e3c586c6a037234c46b8070a033031c038501783aa0acc14b50159e2218142918644a0230a5c80884609eeb0d9c7ba50138c7e164c1b3867b0bd611927ffc63f08d2119c2a18ffea0231be438287489fbb3f7433a500f8f261cc2806c4850cc9402e38286f8a0131dfc3b5500784660832802c2b31e1d3ff67fe879a8ddf1ea437786618c6a19842e98292a00718d430c8660a0033ce43cd4fff8bd619ea79fc639025a3c3c14a85311e7d3ff63d586ef1e1d3fee30b857f0cbd3fe62a385f308d53fde1b385509feb165c2a84ff38576190409b8f069fe31eac37e4fef878a0eb27f6c2b51fd708cc16d4fe986ba0e2a7f3c34b00e13eae3208f0505523c1c13282671f553f9613d80509e0b19042a781e303ca3c127f1c3df08253f8632082c50cf113b6276851a9fbf15b42dd4fdd8bda0a8a7edc57b0cbd1dc63b885329fb3161c3394fd78b1608aa7eac58b0aa13f4e30f86729fa318cc30c86629f9f0fd475b479d8c8204dc23484670a9e17dc155468f8d1e1e727c6c63706ae158c7c64fcd83be15427e5c64103be0b142ca867b0bda0aaa7e4c6430d093f1e32081df058a165415185ed0cf51cfe3d5873e9f8b0c942104f358c823cd27e1c6330aca0ad4119864b1f830b6c7dfc79d0f3e1bfa7decfbb0aa109260748114848f09240338246887b158c7dc4437887a17ac21b4fbb86d20d940144fb98c6a19147dbc6e51f653ed6192862309f20ecc1d48229018e02a27d9c6350c2e15fc33044eb897a13aa7d8c4c30b1e0c9431184f89f5f0b1c33a476d8392071426c47478986131c0de46978d2e1db429946938d261d1a7d6c79f0e813eae1b6836b00513ea61b1835f00513cde79b87409f4f156c3d486970eee3e9611d85a29f4713f42734fa19f061eba7cfc4c5098e00a2332c6350cc91c663bf87189f3b15cc32c47158e2a0e027cdc3b5075d3e662d18f978f3a1e7c3bc4f93846e3e4a7cacf0b0eed3e4e2ad8f710b461b7c3d587769f23122c1d74f8f87ba11bc22c4f8d8f5a1a3c3a087a90d2e1e6c23986450b9611627c5c57b1f1318d43304f87847616927c2c4c10c1215bc26c46e59eda1ea234ac6950dc91a4631a86909f071e4c3b44f8183b208227b8c1d31ee13dfe3d7865e8edf1dbc2994f7d83a60822348c1d30d213dee3338f6904111b8e29987450efe1dc2348c6670f621a44371823304113de608d810e9eef07b42d14f7587c6119232fc6350cbd1c5639f87ab0e293dce0ec8f71846e08227b7c73f1edb1eac3cd4f6b8efe1b8a7b4c6e30efe1ec27b3c0e1020109ee3ba869e84c7098c2fc80ed051509c613885e504f5039e02381c7043206ea072c0e701ca17e27b2c25905453d8e087862702213c0e12b828a884318947814419883210842fc4f6189da0d147a74f5f8c1a09d27aec18703391bc615986f0844b3d7470683331c2d062611282a10312079a7aec33b066e38227adc3a11eb60c9c1cd82e307153d6e19f834107153d662c78f5786ba1542000c00900020fdc17c4f55801200041fc82f89e9f011c7a74f53859216541664f5186c215427a7c1bf004e0c9a7a6c049068a01c27a5cdf10cda37d27a4c4c30c7a18742fc4f47827604fc13c4f45828e052c13c46c58f321b127a1c1c5008e061c0df40038012000c0008051062a1a64387c7970e1d3d061e780709e7f176422f4f3d869e01c2792c63f09163c9279dc59707653ce63d586ee9e6f1a3c3d644d78982135a79ac2a5054e179429e865a9e67189c2fc4f31831e08c40fb4f2f8c7e0d842354f2d856a3a9a78cc63f1e313cae3da82db0e071a543814f29825a0a62793c3010051125631f83e3092a3c961b384649e3f18fc1f1849506ce11b2378c6351e3e1a5c3cd8f1d0de21a3c3d686630cca171c29086469e3b0a542e68f1c9e471eb4790c79f0de13c7e31a86ef0f520a542e986629e3b0a5c29286469e3718d439f87410d2e1a3c3cd87ad0c8a148432f4f1986ce0f8c2364f178c6a160c0e986611e2b14cc3d6876f8f3e1dba789c5fd0ac6191a788c63707ba11c422c4f0f8c6e04b414b4f0d8dfa3c2e3d587a89e13159415a864a9e0f11ac2fb82a89e0b11ac1f483eb00513c0e2618591037213e2780c6210cf5145e032806b0499145628a806f0a2d) (ReplayFast.packedGroup 6 0x18e414b44cd8976133207bc02d01ed139625e84e4832700bc0c942fb80620bea17cc03105f10bf601882fc812700ac0494107807a041a0d5c03f035506a601f81a881f700b407d42ff80620bfa0d6c03f035903e601680f8862f010418b431980820c6218ac0410629198e31a866289cf12f427346d98f3e1b62393c79f0e4d1d5e3cf875a8dd31eac374472f8f561d92390c7ab0e5d1af63d586bc801f1dd4007470b8eea1c2a364c7750d911aa63ba86a88e231dd439047098f161c22368c78b0da11ac63c586b08e0b1e2c38846dd8e0a1b72360c7050d811cb63ab872c8e371d5c38d46bf8eae1afa3aec77f0ee11d563bf877c8ea71e4c3c847298f261ca23a5c7930eb91bee37d87528e1b1bec386473d8df61cf2391c6fb0e451a8e3aa86a28da71d5436946cb8eaa1b2a350c7990d411a263cc86888e0f1e643a546ed8f321c1a373c7970dcd1a1e3cb86868d9b1e5c36645db8f12176a375c7870bb51ba63c185da8a671dcc29942558dd60952373c6e704a91a8e37682548d431ba412a40518d46014234dc6a100a11a6634d80508d171a64028400f8d16003a346c68d001d1a26344800e8df31be43828f658f6a197a7b1c579097a3e8a7b0c485025a0a542ec8635052e14c42e9852b0cbe1d063d6879f0e821182149c63905250a6631c8298852b18e414a46458c661912326c6330c99192e319864a9e2718cc789445d8c6e1172230c63708c1116631b845888b718dc22d445f8c6e117a267c4bb099d134625d84d09ebb01147bc4f01898640ea760c3c520b139562b690549c9f15b48244e4d8c7e3dd2725c63d1fb1321e24c901298bf16547f04c3f8c7a3f4a5c6c0451ec51db6260876c923300d47b34249808a092248bc63b1f3920963208f64904307147ae4189811606223d4c1c91ec106ee02381ba837b011c0de41bf808e06fa193c049064d19de31e86768ceb18f433a46798c7a19e2339c63d0ce519ee31e867a8ed718f478041c1808e07020cec037033911a631f846888cf18fc23342ab8c820aaa236c63f08d9119631f846488d718fc23546578c76195a0c6c4c7031913e626184f8822301140884115808a0452089c045022502a602180a8813300cc04c4101806a0402087c045021d136626084d889bb130426e44f7898613da27ac4c309e913ce26184f289e3130c278419b806e066a0d1c0370345067e01b819e834300dc0d0430780720c1a182c03906090c2e01c830a861300e4184430d80720c32151c64105450a9632082a4854f190415342a98c820aa226dc4c109b5137e26084de8cb718ec32d46598c76196232ac63b0ca9194e31d86528ed318cc83047478c66417a398c63f1ff10e8602387468387288c0e185350a760e84249891502260ba41d48327004202a406182331af63a340b08df48743154c50e8a050c3612f43198915022628941d087a90f561e6c39885fd09fe191450b857113de3c5c11983711d011cc650e89150c6628941d087b10efe1dac3d487ab0f1a186c2c084bd104a208427285fd0e6116760f881ed190d070e51181c3143a281430d89150b0212f44128821022617f42c98a251f661ea43d887ab0efe1e343b5859d09ca1cc6318840d1b2a39346bd459d943a28947d987af0f261cc450284870b3a30fc0e08e4a8b3b2874502861b09c618bc5c643a1890e199a0e1c919143a281430d89150b0212f45118633022616742fe80670386145426083a1122e139c3b487930f5e3ecc7278a248743287425e8915104a20847408bf918b633dc174809d1c9e243c5128e7d074240a248bca1d140a186c48a8581097a044c10289171c9e289424386670f521ec43d5877f0f1a1dac318840d09c9070e30d8581097a317c62e8e8f1b46316c68c82051caa139c0e18765004e1eac193878d1dca10343184e4f8c7a124c33982e90bd2316a725c2d11c951a1e343800e9c9b02fc4874c3f889e287427f8a17098218bc727876d0c1a25fa5c7c44313f52e3620883db13f5246648a84fb0466246248bcccb171a2e3c62d459d8a3a245c2ce8c3f0a3a246261fc2331229244e16c8e28921f0cb481a459d8382243c032859d20ea048408d8df51af6057c0ac8cf720f636ea2cec0651c9a244c2ce824902320454714801d015241e2489c5010b3e244c61f8c3d040a342462dc0a9010e02242a8459d807e019462d8eef1b46167405f8ec10882048408f8e291a9a035c83e8913040a056468c907b1bb941f601685fd0c2618c43ca877f0ed61394196907780a203dc357869a9d8308dc760490f921e24662279074921f243c2808918921f243c48cc2371225243e11b86131dde16740898da318b617f44878ec1088218c43ca878d0efe1eac3b587a909ca103c77f8fdb09262462760c90f1b4641dc0b58ec11dfe124c1684e4d9caa167c726507b810a02a283ccd1902b6377248bc51d122d41de6d18ef71a32102c2068eff074e3b9248bc91714463a3c2808a1e922f288c11b8916a0eb3a3c3178e84a0e708ec119896a85d30ec41d782e9064d41c619384c505d617e2837c54903ca078c2fc906d87ca0f9c014506b8a92151c0478f9ea0d337ec16c8e62a0cf055c0a8807f013141962bf84e6a0c7010c023822ca0c318dc31c8a56a0bf18dc31a8b00a0bb012421b46678b02185c333505b85b2389a77ccef91c86)) (q (ReplayFast.packedGroup 6 0x432448b5013838242248598a25217e42248658a0f2026288c84389ef0ca614ec2b78465142e27ec1f482f7219b0c2c76c501393f6432c50781c1211231642c78367202628142218ef51df611d44f783c3217a0ea40bb831d089d432e84481c1216628948618a23210e27bc86389faa1930aec1668ebea18f1844862d0a90ec9430e0e090892166289430889fb214b0f7485250c186c2119285fc485090e283c502863f202542f61e184b6a1770c941d450138c460d9c26183e3064a404c21a50b985ce0c12859c61d0b1a19ca844c47f2112124c245848f144a283c50290b3216f288c85ac60b12fd42ce1ef8619214a27ea858c09103f942be3d690ad8d1e42ae2b282b50c8d3c6e78d84590a4614a432286e50cbd422623f8493144a122c507848f140a27ec1ef8619214a288c84490a98d261ecc33150a58c0a11c43cf8f1b08b21eb485250a79e161164852c5290cbd0a5614a89dea1470bdc2af860707b60fec39587250ebe1c84266841120b713ec18784f08edb13c427b85350b221db482d81baa14313ec84fc4410c6142763728646a0bf1cb43d2505b830e136281bc15908254056323900105293dc617b83fb06fe1c643954e1d8bfa185482d84431e220c3c3a18e1d09e1394e2ff83df0886424a333c58d0c3a0d0c1a884f08c3705e425c43b982b236120e1c1c9037507060e18f7107720d9c0e0861b140a121c80a8a248c3701b41f18f190636112c21a8437075703a45c641c1877227ec1b381c3078e3dc40378a1d075628142218ef506860d4477183a91dfe165c27181c11ca50ee67b88a0f0cce070c1e38a0f1ee2287477683ab140a417c1dc908d14450ee6264861b065241644f783b906061c7c76c870905f60bfc189835920b50eae7b88a1d206e28941d5905ea1373eb422c466789061214333508f85f21c340284f71838601b450e847f1ee2288c2478a050226124c512857f1ff61ec43d790090ea6423a84cc44308213dc623f8f711439425e62d83aca12b1cbc3c64e1d8ea613ec3184e139c3a384c2068d6ea1270bdc77b5091810a02a27fcc68f0f1d0eae7fd908d14463fe43d6868f1f5a0eaa841c2b70551418634d86d30351416e1ef84431e2210448078742971f077c15146f98df23d820e1cb8f20c2070a80acfa31f3b17ac23241c3971e070c032806b0a3a3bfc7ce81210236389c6d0815902be376c68b8ebf010a02a410f905b1d193f4e27f8faf8abe3f4a77bc46f202a1d925c7c1c300d6287423f8493091e2894502857f1ff61ec43d790090ea614748418a23211a285c7d784ff02362e3c77b508388fe3dc62498a251ff63dc43d650559ede1932808c2f71dad1e7e7d6868f0f3d3ed601080a89ecf041c35c868a8387070c8418f67144a3ed4502848720a93ed60e190831ece28948088f67144a287462c8c571ff6417c8468a231f6a283c1f18efb08ca0d844f7847513f53ed68468a230b2e1eb47908f8d13de0d742b8855103be3ed47b089de9ecf16548408673140a17ac7b39054a107122c23f81c3143a283c2498a250afe3fec3d887af20121d4c2478113140a420c511908f9f5e4236304856f0ca53ebe50e8a170a2a17fc27f8faea10728747fd87ad0d1e3eb43d78617097a420a844d089025a277c845c2bb0cad42261ef846106ae27bc843c5730ca5420e84189faa10b0f0c1ae83a8a1070f7c31984710c0a1e141278f110efa148c091812d0c9a277c1568fb5055142062ca8c3ea0ff165433c4fb583be3ed283ec5650c8941ee26683fb0e5a1d8283cc5630c89070e0e1847f20c3418483aca2520cb121c2428ff91409418623f8fa3206e17ac5028f67890640ec5074667944a40dc50241c38386245450e83c313de199c7b39054a0bf287450b851509fe3bfa82cc5fd2091415650289fb089e110c77a50498ac611cc81790339ede1912333c4930916289450786670f5a3eb4819503b86ce11927b3cf67206f164c61f50338eca27ea817c3df08e640b61ab84589fbb164c24986728387070c7ee90298c3e126c7d15017839e146280ac3fb0e521d0a809c3e308da17e421f80ef1eb93f760e18a251fba11fc808c4851ff339345074fe181d2043a7eec1c3091e3d9a7ecc48907c611927e9c2f70999070e12381c29f6b0acc4ef4faf8c361394318840d1b453e8e2c986729ee31a3c7d6848b141e0eae4fd84710f3d0ba62a183aa8387070c23f844f0961070e41381c31ee22874174856f0a2a285c27f84931dfd0ba67b882e9089e124c7cec62f1de93dee171832685d3209c0e18f710b2618ec2498eff05d2315c28e806718b53dc641381c3143a281430d8915144a121c33387b10f5e1d4c7bd86530bf618244fd8f71142d3e3e27f86309ef71d7c50e85530ade15cc50b89ef0bfe13fc26682f713f53de615d89de820b04147bac6870d153dc627f8f6d888618c27b3c2d11d7d1d961ab87649eb718d48144f298b1e3ed2487c041121d3c7631990329e1318e48084f078c6a3dea62dc04318b51eae00b902c8f3f18cc80a47998c663c723cbc63d1fb91a462c186908f2701247ad47918c823c1a3c5c6391e511e2625e90648ccf18d433347878c7a3eba3c1c4bd206d1dfe023902e8efb18d47b647758c72405a3b9c6331e111dc62be8f708ecb18dc7c74001866a00023adc0cb049913a625e84e8852f) (ReplayFast.packedGroup 6 0x3fa28dfc7b10ebe133c0c78272a36746cc3d851bd891210d28ddc7570ef146e628284cca36f1d5c3c751b584ba03f413a51b38eaa168a8d8c1031e0546be7ca85a0a35b09f47ae51ab9eb20c9a8d4c0ed01d617e28d3c1dd036a164411551a58046007c0618119015206cc087519fa33e1a2a8c1c11b23050e561ca853b0719468e13281e305513e6619582df01f23e6417c51a18e3e0eea7abc309060a15c47ab519f8d9a06a410080a8a33b00ac05c868aa33714f42a783908003000404951998ad2146a8cbc60d09bd0ec607a83f704ee269a174c2e9076146562c6867aa3270be438686aaa26b01ac89a51918c423e8a8c7c6a7012546362c99056a31714d42a183909f331c3435b420f8aae3e620edc06f0495075e19d859f0412083c0eb81db01663dd21c3c6250b2206e427943838c16196a147c383070e1542143c28f0bda0a1a8c4c17d0da61b2c0d584ff0325461e1ae8390a30b006c038516b818245aa077c0ef0bf1460e2138110a30309fc2fc5137a26e03e28bfc4d50611001e00380928d6b1b2c35a517d82fa06aa330cf0b1e7219828bdc6ff0dfa3c847858660a2f317d42f4828ca2ef18e42e7875d0dea1ec433045cf8b9e175c8bacf8922e73c8c1494f999f32191289fcfbb227d45c60be819303561324270851a9fcf00e47f3516f867202f481a516d855e264a8b5c07d013145a6393878ea2cf0fb42fc516587be0f6c55c51638c2a281a8b0c6e90f19457e81884cca2bb174c149515b867230ea8accb8302be2d2a8abd145075945566168bd709c631128a9c3f501f140e6062821f2072316a8a8c6cb0d35453e2b286050c8d453630089ae9f43185c7d98fa10f05452e0ec820ca29301f40544f7b867e3dea8a3c7530f5d451610f80c504893cce320825f1e6544ce12f9132a287046408951418b1e06dc27c46bb81ee1abc35d513f8b1e154289ec53d055144ee0ef90f8a273157c87e51378d521aca89ac065049544ce160913183be0aaa897c2eb07d944b61ab8380a2571844331512982460aa214ac2c50529449e30c8662a24b069410751238ac6192a890c5291e21447e0748110a23b1ecc3d286650cc614842e38644a23718841618674a2331514155479985621e6288bc1d91e1d445630890f4a21b1d24349900b0f664432889c5d30f153c1e2c18f06a223163c311832509e1443e1a8851e853314c414c510d8cca198c29585d30531442e2c18664a213181432451078c1619523c3c6210b2a1e1a882c6130f091e2e0ec878aa20718342fc510187ba116a87fc595058a19ea87ec2f709a143ee15b8259218642d287cc2b7104942d615b90b4a1ef1a5429950f58c8a43ce3728662a1e302a41d750efa0de0aa2876c3c321d70d7485dc58f217543a62b890e78c1a135a872c07d0051438e2c18964a1c3110c20950df88860fea86ec117021d436e19d83bca16b0964152507589f613ca819c6e90f35404e1ef83dd15593fce08d81129ef305b436087488f2f13ec26c42958b2a077c3cb41c18382404c14a8f790cfe41d27bcc2952026070433f8a250c22198c3d68f211ef2283c7f990b5052a0af44bf4ff38a7614f42348ff3024640ca7bcc1c1052a19fc51286110cc61eb47908fad13f61d944f785731ef242d685a865a9ef30ab47bc50d9826e0b3285fc53108c139367b7845c9b2f043c6cd477384b209d214ad013052a178c81d8772940b164c1d7429593f6288c8098773052a28945028487217d281614a8a252026281423a89ef06c211a409181370de2277a502d013052a28947268a050c0a0ad432486e51fa10a56809829508ea27bc1b08469024604dc86a89de9a17365c0af8d0aa1ab433c84cc79b1e721dd214ac2b50c0a404c32487a10f361ca479c8295140a0f6c22183fd06ce321c07a846508d225fc2fb812304ea0a74819d0cb13bd0a5631f83e31e32187c23281230a86151c33d85f9049e0a7c14a4a1d8232043a48ac3db21311dce4fd8a2320260704507868508e20f743029033090628142c9861f0cf61dcc4f783570ac619143cd873f08be057409689df058a43523b9c5930c3e19ec3b9835d07861e8c3cd83af07523dac79c873f01360c9450e82b51e7e277c16289150466074c2c0820ca06711c430290d913de158c8198764a1b311c43cf86e107ba1dcc3cd873f08b61164091812d0a620d5429489df0b260f0c7e583af122a026c80350d787520e341c8831f063615c418450d59f862452869c2b90cb5434609b8faaa027122c80950cf8c0a42aa866c1371e5d432e15790c983aa0a5a85bc3db07f542a612c85f8a027283c80990a9216d430e15481df05a142a685490b708fe124c5128f1b07be123c50243bda03a0ef2809ca0f2026430c4f7846f13f5430e0e08a0f0926289423f848f140a18647e48a230ae6196c15686630f5a3c847bccf611ef142a623889faa027283c2498a2508fe184480989ef06ae123c50283df21521162809ca0f09262894308847f091e28141ef8f1b1446404c854877c9e3718442fe8f1aa1131a3c32250658aba180c32250138ae604b44ef82bb0cb507060e09089216628948329012a17f39345025013a026178c84490bf141e43044f790c3144618244fd8a1708ca0bdc1b590cca18727ec2f190c113de11d477d50bfa11207048598a252186288c4fd90c713de))) (q (q (ReplayFast.packedGroup 6 0x42a2972c25b04ba3eea971c133025e3e7a89fc4c30c820a84168913f0c4a4b860db84f2a5bf15b41ae8ec10447088c96ec0c518b542de23a90b6a5b708ec8558f970b494b6611b85a2a5af15f410652d5897a15e434b52d393c624ac2108a669e6b3cd415381df12dd1ce62b78738a5a3209430592cf8a7a196a966cd05196a0fdc687438d871a0e442b882fc9fcf097c5c74fcf8ada073c2db8fe7071517162fe85c49a7b3f3c69e528d85be4a32965c42f022100260049280a5930ba47bd929506ba163c1d752c7860a4a5417283a8a58b0b8c7ab52c38d4a4a42960c56909b14afe2658aa89b6305746d852bd9fca4aee35981fea573020c19340ef81e203ba95bc37b256b01d40568092a56715c426c52b182fa06a2957c03106663f92956c34d00e14aae1a18070a55301dc953c093254b1aac951c72307754a8600e8098a3431a748d0529f8e1e0c5294ec4d50a3513be2778448a5370d2c1845299868a0c9a94bc351089d440e12b910285bb009416e8111080a0c5294ac2e3067e0c12949c0b906f2024a948c07701251c1605c80928937187c24d927280131c7c38e87050d4a00241968314850746a4088427d84fa0a0c2fc528f86ee0be2946c40f06294a2e0708110a51307347a652878b2619e2004c00901254a16009801900e14a0e008801700e14a0619683baa4ff0df4049508f80820b7c847527d9ef6020e2c784f28103020404185508847108c93b517f869645fa151c1c5054549ee016869ea4f300b419c869e862f0b7c2718316a4ef046c88f52758066032403852738b2619ea938c2e906ba0ea48c5926f8b2e4522936c5fd0c8d49ae24d90fe8cc30754330526985ce0c2a933c4930916409e8138b00a4cb15a481f4223842e088c2a8526381b249861fc8f9883ff036407b41f583ea14940ff525f8236108c088525d82fa00fc34d86d3046606a292dc03f0662138c34d86d303554966013819ea4af036492ac3f50f51494e21580ed022149460748f5ca49f05f40c9524d8ada0e4a79ec0d31e79492e01883351fc92fee16a8bfaa49310345c54be185aa0b645f05247810a3e7a922c045008e45e2921c0af169549062808abc910b0d341d448838982130c44184ff110948fe261850509fe2a6c17b8ac4a47b130426189c10a02270a919d233184e0ccc61d523b8b6a145291cc0c1229148de05f80b1169548d6018802f178d48ce19d8337183d48c605a80bd165548be29f8547075148b601f803b1681107e1a1841ea4572d942068b58a45313042618adb0a0a2b8a8d7c555235d489e2578652a44b29d427f8a72a447270c27f89c6a443132c5d9521f808200f45c04aab8982130c55584ff155148762f485f308760e6c21c521b87f2269a90ccc5d242f18bc623521586a2146a5c4c5e90bea2e2283dc55f05ee41ea8c0cbb307ee2ee27a7c4c1098a0c2220fc4c3098a107c1934881806a2202621c2d917e930c65dd8bef85b22fba5c4c10d05192d5e366868a96ab2f0416c8bf6912f30c4621840d17112206071807f1f3d1f7e33e8e4a8e73182432d44ed826a04c401444d38af618447c44433868a13b2073c03d01ce332a13dc27b0891039e0208d0701ce134c1428d0f0e720d1421947398c1a00fc67780410e72341a269c0411a0e134c1428d0e89a7246465a80411a0e1f7c1fb8d05067e039c0208d0705fa134c21947a981f21adc39e84488e7318bc68c84ed839213b217ec2e306110136002804d08920bf4277c70b0e7110ce3178d1881cf010468380e7050b046c213827f8686113a0c5c367075d039e0738ceb023200fc67780411a0e2d5c5aa827f031613bc8d4810e831700fc67780411a0e2d5c5aa8a1d004a008c07581bf031601bc193427f81ce33ac08c803f19de01046838b5716aa0a04142827f04c6062c08840e7807e33bc0208d0716ae2d54073818b0f5210cc1408d02886701046838b5501ce2d5c01f8cef09de46a408a818b885a10cc2fc40e7807e33bc13f818b05b233dc0738d028f53343c01f8cef0082341c5ab8b551ef634147a78f430f5233b426e8d190996220422188969e9f3d3c140828504c604427a7c06d00d60c9c7a782eb050a460248cc11712310a8e0c3819a84cb09940f182a2a42713e40e184f0a373137c0e684d69c6317fc8dc4c99993238c40f78e5ea423030c848520f86c211a2906c3df08c1482e161876aa39f0bdc8e7520986ba0f1485d51078ad60ae488345c5a13a197a2e1c5c50a6a170a903c56d07a216ea902c7310aa1480e08c8110a4033dbc22f51ffa15647f67cb8fa4a3f719148fccff90c6147de192911123e210fc27c8f5d0392008c0dd51f5861e0ed41d451f38e5e1e6a8f8c3250c4610d27dbc6191f6d47be2318faaa3db14143184f5989863d6280ac2b1202947ae1b383a8a3d313f42bc8fa4a3cf072c12251e5891243028dbd1b70c614256318909509c9478e7c4852b052547863a9877aa3bf08ec0fb51dd84be0a8a7d2c55b1f49476e1bf83b50b75476628591d78b0a16ea61fc587187d0dd61ba81faa3ab18bc1fd46eb8eba1baa8e9d0b9060a0b8c21a51d18ebe1d128e7c4cd06fe473638d8760a397123433941a3839a068a8e4c34b061938e671d83f51c71471e2bd9176a38b18f431091c384ae17e28e0c187037546be2bd86110a0a46bc7c44fe98786) (ReplayFast.packedGroup 6 0x3d2c07e80ff02ce043c6af539985aa36c29cbc4af02f2316c1d7539382f2316a9c7c5010b45396e15b89809a5f091c6d990b5092639b40b3815d1aea24646974de387860eba696ce5d1bc612b409d8d2d1cb536c66d88e5ea6e32c2427f8b0e9a730fe469c53318bd611b2968ce6d08aa36ca898c2c522613cd6586860705ee3cd48ddc3dd06ae117a7d5c5550a0a3eac7184f7788de3dda7d5d1bb0b45099e13386849e6b474426846df8dbe0b6a38ac54307150b96172830a84cf4dc438a82bb048e3f9c1338a250e2a0aec1238fe71e6a182c982813702463eac50d93311eee27ca7d5d395266211bc4f94f35848e3f9c4c14267a6e21c5415d824703be080428b8f350552088410f85e504b2099c32d81010a76054425384af075d3e4e2b98fe89eef181c2aa850507ba0bdc1ab938f09991c567d58123057604dc097813327264b4430593050cb614d429b853b0aa63e4c7bb8b0b15fe2a8c1ee82f708de0d5c74a8e7708be07c438a4f9384b20c2c186802700de06741394f77a7324e5c11d850526623ddc7448515239239dc17b8f92a663141454882f71c621d2c3bd8fa50afa284c7f3895a9eef141430383dd08de3ddc9988a9f0c2647a4318877b07e61d2c7184f7790ee1e543c787551eee3eb48f4852908c22a7c23f84831e522a1a9ccc23b15ea2a6431b8a1b1fce258c2be81d326e54e5e11d8e5d272a08ec2828e610a2a4cc45488a1305ee189472c926921514cc62378f9390e621dc4f98fe70c4a24e48548f93034a4c54998832107d94e5657a846f15314e4e4e7823b138a26fc28293930ae6260c7f389090afa3e943bd8fe90e960bb47185393938a268c17b846f1cee4724744538fa3a2117a7d5c2bb271e0aec4e789c50ffa20042ad84bb0a0a3eac4df86371306097c7f382a91212074429e854f0afa3e949a7877b06ae1d2c4d18e3107864e46176838aa71f096430592cfa59e0aa29c6c57d0b454dc69b887390d094e2e24784b2a6e70f74237835717da4dca793c57109ae3c9c26c5389832e00a29c3c30107d94e1623783570eca2fb43714d2d87ea34b27f3c2c11fcd2eae7b5855b0afa074c3ae92d71756058c5f8538382d214cc34a820ca1ef056c0ae820d17e243da9c0c637172a4dca0cdd35503360c12861c2e506090a9686182a4a6ff379409d8d2f9cd634bc6f283f5095a39a29becd2f07ea39a29bdc5a326f307dc27d818f09b14dde08f8100a6eb14149b4432380920c8c01453738dc6117a9b8c2bb0d091cbe3978776a6df165c11550978a8a15242a79096a6db073c126536b847608cc4b64f419e8211929b4c501160d068e2c881b5031a068c279408d811a01fc1c8536787ba117a8b4d1690c614d96069824ca6c73d7421f51b9a372147426b419ba6aa01bc1a5819b09b14d868ee85450ed54d7e246879ca6bb156c0fd535b86f600229acc579140e1804280855b08864d5e2d191e1a3c218c2793c1971e4d4d5626f91b903354d4e2438fd0a6a31214331509b9f6e0f7c240909b0f594d3e7d286970eed4d3628285550ebe1b6c3aa8e3103f60de42d34f778ebe1d547bb84cea69706e49a4c62505114d1e27d85a2a68b08dc8d95081892242029a1c5050cc14d060ee81b303194cfe2ae8603099d19862be8660a67b0fa4276846708d20fac1b68028a67706dc0c643e987d20dac2325339806e00d41384e4d86ae11cc72690649e8317cc2a843d387a63d0299bc5550a0a1d7c3aa8e3106ee168299ac2d323653e462c48f90a63b468c0ce51b38af6155426985052365446e88d854526394c663cd852b26314cce242812d0cca198c29585290ba23c22998c325091e3ca48a08fbaa3cb0f8c8f2532f84be0aa2996c57d0b062b32995d14709a54ca636e87a6a13b42747c4502b87aa40aa98fc485156d49062829240820b00f408250ef8c8243ba7adc4bd1eb53ca62618f289e2b18d478a52db8a964c7a8c2c039230913be19a84ee801302e400452c5867e4b12847c32b211d41be320906ea0e3012483850b78c0a42da96cc55725b519862ab92d88b9f0abc33045c58c221712293c5270b9d1be624286f89def0f7477b50938c0e424a7c9c57d1f25407e022901e862f0cdc18b51038982440a993c48b21791e7e238879ea64b0d24227529d839a4a720cfc1cd033d0e0e15e8382a5a30ae4968528b822e4a2a935c61f24d538c62aa8e30a35b03ac8d651d98ad247628a0c62522814c8e0e5819c8f13185c3c447838c2e1e0a3bfc1c70efd49be060926ea38307148e040e78076039a17ec33f05f94c861a48f4ea32b18748ca4821806e208278ac4bd1e2a3eca98fc0ef011a04e298ec2c323b94bbe12e92eea6371bdc349845ea6333ce41495317a52a13c28bac5210a4a45d298ac62509f14c4e183802101314c461a785b7261f073c28f530d860a4acc184530b867202fc3455309869a113a983c2c104894c162b9865aa53b0d2c94e53038336439c0ce530180de01a4122858b04994bfe2c4824aa5fb14ec1d752fb8b2e0eb20cfc4d5033d46161e883d7230a0c128a9c0d922a54be60629090a5ef15142a783b2a5eb1a9495a52f3844e154279ec1cf1e794bc6046808b0aa14bbe12d8028a5db009c0ce52eb8b120d742b68550a5d3158c1ab847306fd407e08c901ea5cf0ccc1f9837709df13bc17c50a98c82)) (q (ReplayFast.packedGroup 6 0x43042f18e7912d624a43e887cf129e432c30a84430de61d4c31884fb1e4e3a0a73cc48d2182178c8f2813502621804091903914d223ac4738ae92196185422186f30ea618c473c84fb1e4d40e686085e323ca0dbc09a8131024615f49869038a1c31854870530d83b241cc15782970dea1b6c7b587551bbd40e6839860110922134526855b0c2a110c81c8f2709f64d5a81cca5f175614148f04d318d0219fc83980a3091a0fa409a81231a6225ac49487d10f9e24dc157855b2196075497786f50db64d340fb8961031e39d63068f469a6312341f481350d0219fc698860d1cea23ac47384ed25de065c7a3c273028609da73ac60d091a0fa4091857d1e8e076415782970dea3ce436d87550dfa0b6c0b9855b03ee063c73a4f478afa18341f481351092213451a84ed25de159c0e981971e8e39d43bb904125ae1dc404d81a5031a14f42a2854f07664a548cb4e759f4a169427d83b509ba4c341a484b29a6312341f486810cfe0c2c81c8a6916122a8417b82af1cee39640a181451a6232341fa837b1cea12a47395039824615f481c8a051d06168c79a8778940b281451a52e1879e0c22933c34b060940e62ac8555152d3a0e27d85050a02233c4668a19160a13b4310858d25c128166b48a5e814719fc34080a3140a41cc0918e79098218342b890392196075437a86db1d0644fe9ae9113812243c61e191869d0718f47418a22a07318f44f08e838c4203bc09c83c3011939e62c984931cf1377e3b8855b26ba15f496b81f7256a168c0be86a70a0a1b1c0c94d7d8dfe3c843808f6b20e6432c534892903a64b5c2c9849306ba35ce04d8de29757297c534903912512816340867f20e6048c31e8bab14ae284457e8959151e35cc31085590afa432c260860d22064b6c07786f502721d5401080850b4a0fb41da849114092eae091867f0d0235f4306867f0d02048c6be84c120e61da4741846f06ae46ec6ef84930e8a1d2437f900b05b605cc8658a69175624a2741d073024618f44f88a35126e2a84310855b219615f496d80ef0dea04e43aa8593092602147cd85a49afb41cc6be8ddf0ef23a0c49b8aa1152e40e62be8f518a0a3e92741d1bb1d061d2452f900b21953cd679090ca804b009409c4e83a3763ddc3a48a6912d637a6805911681471a0433f863d20e60b549bf82c90cda19a433582571bd237e41ae8de31cf2424405184c10c1a03bc09c4de99c3e0ab4091846f1bd2183413a813b1bdd39e61e1835d0752378c17e9091012e0e5270fc2af14ad37e61578a349bd30abc52f8f7714d1377e7d68f212376432c51a4d7d88de35f4300846f146a2a5c49b8aa10afa14147d585a307e61dec3bc87531e42444c3184d7d952e15545504d7395e62bf44ac8a8f0afa08dc6b4c2f71f5535861c38b128dc715b47a8415182a21a0434189d102a21a0434186e3056e3f9c5134d2d8b1216fa371c1510d021a0c37189d099f701ac03282448dc709640a886810d0623e447a82b70dc642d415491a30a7a15142a4854f03ca33ec69680fd005216e481c8d610716359e17183ac9ac316e46978153094e0eba697c0cb013134b61388275039618340ce4cfb856e096437182a903ca153c2a2853d02a21a0c34091a311f223d43208cfb01fa00a46968aa507a20e2c1c882e3012e425a696c1510d021a0c47c88f521a22c0423786810d0625bc1198e5d05aa37bc1e584a702f243c267dc2b704b20aa42a2853d04e209d4306931d039a0f2c2df46e382a21a0434182b711f223d4868896f025e04cc7cf8cfb0b6216ac2dc92f90dc643e4132854f00520ebc1d6849f091e0c8457687930886499c75a46e392de074c2da85ab0b62048c580874711f223d432082a1227e4bac2a88b13154a0d5425e858108de159c37191ba99f7054434182b70d0223e409988f5025e3e7c8688b0104b218043208233079616246968aa525d60d740f182a119f600a2696c12307ba11bc2b391bb0e861ca469680f50282100473f8379192134b6237827104ea063c3068f3499f70f2c340868319f6127c2478e6908862bb267dc3a91cda0c7c2418aec99e337c46d281671abd099e1e8838a82a305441334ce39ace05ac6714cdd99ba35840b58df899cb0b5c1374cbd99ca35a40b58e1e84df09bc6be8163197909be0b0815f19f5054633f815120e60b142ca826f09261daa137c2c503be43e433f898082a319fc0a8826f058a077c2ca90f919e2145c4c0825f0c421dac1458491223d33c616281df21f2165433f89811fce1dac0a18e6b093e4df2137c151026e04bc3208d2f053a0a7c16182a10cda091c33f8cf1142209bc928810f0232045c6f78ded07ea347a137c2471a5a19fc4c0866b0cd219b4091826f095a12bc0bc813d027609d42f085e30c1a10e46b9839505fa49c26b9c5750aa20b946b9848315be2ba47bb8a849ae73a1c74183f31cf109be6f78bad1e964e5c2378483212201a403280c1018e055c63984b31bd607cc004844f1bbe37a4137841a99e30b5472f816102c635cc678810f00ca42429cbcf4b1abe05ac66d527382c632ea6bbce8702c235da697c1511a5e396e3108d75892649ca697c24726fe124c736849b049205846ba41518cfe05441629133216a26020a8c67f1a5e19b41618e5b0cd6091c320898104b20aa429e85490a9e4e649cb81511b4a) (q (ReplayFast.packedGroup 6 0x56c16d52d389f6140426c84d713960a8c94a862509ed4b461c38afaa4cf13ec2808387139546ee7d68f2108be14c414b518987b6437a8b1c2f11ee93fde2cb8ff6a1ef0bdc71843718146166434290d706e13ffe0dc828886e3028c6fc871b0476166434282bd06e12f7e31281b905190dc612b860b0b321ce4139818f06e243dc5ef9163055e072c751824d00d2147a5efc65b0aa614ec39c8601055e07547ff81f7272a1b5c79c829702461a5e245846886e3196c2a987390c721664300824722c60abc0ea8bdf03ee1b5c36e878122d2258c54c857d0b4a0dc434b51698a0a3ffa8b1c2af1cb943de27d838726e9435e2b983829dcf3b9c1bc8caaa0eb465c13b82ed01ea100282bc3c3091640e62cb83a89d07180426c827709f603d47414f6d8c2a3db238dc0a302a21c6c4ca4fff8ab6133c3b1874b0dba1dec0fb852b0b453d2e36d81fa8e37028c2cc8685057a1c6a741d16907fd39e628286310f2a1d7c3aa8e310b4e0bb41da838a8e37028c0a889950146054411d8df90b321a143059305146e39e4300873914c20bdc38d8e3114b21d8479284950e5a0f6486f8a4e9cf3182c9828a3704ae214c427859908de1ce432d8a5914c214f46b485790afa122c53392d312564cf41c383452676065428f4e7585da3fa238dc55507ba18041ab82f71eee38c409187610e361cb41c08401012203d40aa4df9814605444f18df91305387e36e81fa9bf3166434282bd04760abc6fc93050c16260a6fcc1d513e6156c39c8a1b0a0a0bdc71887630e961b743bd935d0b4e0dec75191c91d29378e8b5814e9b7b15f47b587550ee236f47d242099ed61d5410485a31b7b069483a4d7d850a0ba264cc58d0c3a13ca5cac44307f91dae0e8875c8e03164c36c40a382a2028c33f82bf132626043b58123025a1c023b5c6810cfe273411d81d50ab60abc86586f51e721b6c7b586fd03f607dc16d8091031e05cc3b582c71b7a395c0ab851701c604023b5c9cd048e241c72b92d70cda058c64c475186920c12380cbed1379115e23791ba814705440518681048e14cc34081c10d02091c2ca82310cfe278438087511422123422b91e521820fa42fb8b948ea30754157876b1e1d1c064f882af03aa1c045f881231af91c061188247105220ac3808de3142212341f4933d0ea2096c0ee81970e0a08640c64de393e2286415781d521964d3437a4db7891a4cf2674ce2519d205ac6b64705891a3ffa36cc35d1bc5028e38280a302a21b6429985950d0219fc6db84571446284415781d5047604b47878db30dea19b436d8db926ba120c0488a0707860d7486b4de986ba4bcc6f14db793e20abc0ea8bf11afb2fb45084d739ae635e40ac8f4a9ae7059c0ae8d5e8e0b028c0a88704972b048c86586f50db607040ea82af22c6156c11d882b10524d640fb84ed143e063c4b3c1dd036a0632382c6810e0a124c0fc81c08e0b1c1436c81230b2a0abc0ea90cb04761dae37a86db26ba024424983c306ba0ea43b4c395067e0e32382c6d90d0219fc382848d03f20fa40e08751826a048c157855b03aa432c11d86f50db620ac4f8882903ee4d34977818f1cea2862382c6d90cfe14cc508870193e21b7e15781d517e11b6633f853313c11a568888a4c8a67124c0fcc595058e1daa051c151014607e4340867f20e629a44b581d9055e2fb457e812d17e236cc550866d0cd635f46dc83c306ba0b6c1d4817302c212cc1428d5083f31a0433f907303f218e429984570d2a2564096855b03aa2e546d990cb1b6e19b437a8db90906114c4a7875d07860d742bc90bb12cd1a562be81d906de18e4340867f20e60abc2ad87690ea204a424986df0e023a1c106847b0dc21a543a786d90f021aa49ae87050b491d462ad82af0afa07648658db70dea11ec36d8f6b0eaa1d440fb877123123e923b4c1d90d0219fc839812d222e36cc6be86f50cda0b6c7b587691b7133ce1c68c93812e0254054453383f219fc2998937055e07545f88bed12b12fc61ee812d08de0d5c98d8f0e8a6707e42998bed891a28161b384688a6715f40ec86390d0219fc8398533151e387c2ac8a0509261b7c5f8870119ea08348b586e10d2a324c3b7878110911c0636f8e6d0cd62fc404d815b05b63d2c38084af17570ebc1aa875c8dbf05a40ae86df041928162ac857d03b218e45ca82970dea1b6c3aa875d26ba21261b985a48a6715f433f812d1b6619b46dc855b0a651da60b192d68a6704b45ca81d90c7236dc9b984531bf237a429941f9909207e422bc48d241d07e6424867f125215f42ad81d30d0241cc3b48a57140a130430685711756124c22b809b03f2083415686e10d2a1b643c0937a83f31304494857d0ab6074c31e809b041a1b8434a86d90f023e9427d850109b229940c7858d03f2316c048817902a5115e22b8e8702d233ca22bc45508ae4b4487b866b1e9612bc82b4bab8c7a36cc336866b07860d741c88de3012e316a502c769125215f42ad81d320e6297c5d584bb0a0a1ddc9a7904106aa4b5c2c984931ae5212633f89290afa156c0e9884d10921a048398a050c1a2fb424683e908d24cf429d81971a63465c93384d897db19fc51a89290ed2295c1ee846f06ae4e041ab846f270a2fb49c140a382a2028a3e8c2e724cd028e091867f0d021804051848d026204d41f48d3123ca) (ReplayFast.packedGroup 6 0x14c423f876313a607e415a823b1bbe246a3b1c2b71f8e091c15b82b50476397238dc6050aae11c4322879b0e7e1e8c3aa876511fa198427d850109062624888898e8d2f274c87b89da8b370f0c36e437382460a8a1b8c26126810a8e1b3869682a30bdc30384bb06ae11bc2ac875f0e321d747d7859b06fd028e1b0905680070dcc001857301460a8c1c1871a8007028c15180030e3502360ec82968007028c001815105460dc40468685144e07546b4837307a218046968b0d1ac21b747b68763160134b605186851a5a16d4046800302a20a8c1b88d6906e615b41e888f911ea183426c818f269e075478786f50db607d404891869a5b028c342808d06e615b447c88f5269e028c001815105460dc41b9868507a207542b6808d0b1616fc27d8d690c021d8c36e8b0d0a162c4c309812d0c020a5c3798f390ea61bf427b863105b62bb4220817327151d8e37a8f0e8dbb15843af86db1a3607ec176852181220e52046c0031ad20dcc05186850ada0f440a882a306e225bc5138257011a0d848f2838b07222bb4176809707b6185422186dd09f614842d58245038e072c3b18b0d05fa13fc27a8b128dbb479457684430c2a0f6c1b0839101220e2c1768a2704ae07643008f6d0db61b740fa8b0d031e1d8e3068e82811b028c001815105460dc41b986851ad215b41e88b01011a16ac3b14bf1888212ca3b1c12d12de076414b86f50db60f741ae83910122025c04a81fb0152148c36c847f1e1102365808a270ada0f44290812d01191b763af8e751a35023627d896f03b20a5c379875309ee2bb431382cf1b663c0c046810d027114862b68d2c800735a41b980a30d0a054415183710ada08cc4b788f911ea499c58083d10ada08c4119896f0b1616fc27d81d5000604b41ee829723761bdc3b3878f0d2613dc22f845b0dba2bb2001cb0107ba0f4409686010ada08c4119896f0b1616fc27d8a270472075447988f706de18e414b86f50de61d7c36d90090ea613dc3b18bf11a362c342858b13097a184c3188785088e0944345869b0d321b3436586a50352064c27384e90a4207f400180929a3715842664bf185da0fe41ca8145029a052c16c8d1a8ec7095c27d856d11f223d43b18b0d0c1a09cc8da819709aa3ea41c547638dea1d7c12b86010ac2133426782ed031e0e2c9a08fa901fa09c236ec3550a5211fc90483a916260c3c30984e486eb4734896437382a2028c15183711cf20dcc38d8683055e075451282571546159c30588ed11e218ec30082bd0e72196c585853705ee0dd41238ea31d2a133423787630ebe2bfc36e879503ee13dc0c78aeb2682122499e43759616396493491c90bf23984312931c86e7028c151871b01462a940a882a306e20abc0ea856706e6028c0a882a306e237e48f08b0d0d0a15a447c88f517e24d3a1b9c0a3154a159c0a882a306e207541578df90d0a23e447a83730b6216d49698b0106ea2c3430684d9032e387e245933c86eb1a142da85ab154a180417b91170d0a23e447a84ff0c5e2c4c3128f0109e206dc94a933d059e127c756437382a2028c151837112de2a942b381d5055e39e46fc86850c724d545808e1f161a399427d85b30a162c4c25e85811eda1b6c3ae837503f60dcc73f4f6d8dea3db21bac5670db60dd43ae4e6591f223d42c4931a9c3f2a942b386850c02132417b8e6509f616cc8e484cd1ce639dc3b1837b1c3d39967328b1309fe0b3c7374e658b0a18942789295059e39929aac15101460a8c1b892d38dbe2a9273cc0a3054639e438d51e1a3c24b4c580534f9602499e31f8f409cf3054405182a306e2180473c825724ce18ec341860b057a2a8c9b587390cb60abc2b38b0b0a6e0bdc74a846f15fe3a8c266875f0f2a13dc5758627269b0f8c2fc4ea389f613fc1c38b109d2b2c2c74a929523921084751931d89fe2c42933ce7902a2028c151837111ea23e43428aa5046625bc15781d50ace499c580863f25a62c342b48f40a63718342b484d90b7e065c251933ca5a7180417b8d61222d499e051815105461b7c1b851e188de180417b8d61099a1d648b3c73f1e723cfa6b0c4fb09fe3582896c46f2259445e26687590ebe3ce47b6c795052e13dc0918f1f15d939e605182a31bf21a0c5124df98146289a6b4c15101460a8c15783708e37274434189ce86e329b43418a6a85470dc438d8df9014608ec6b485990d0a0a8c2b99267055e075473c855b0db61d540fd85a701220ed48c34e798dea1e5427b89b523ca3c3c4df44f78c023db2151c5990d0a15cc30089090afa156c88b89bf06c247944da8615088639e44e28609054647847d242a389f6140426c84d713960a8c312927d09ed445e157857d22ce3e943bc8f21222d459e27d85050a0227144e586090c4a136415180829ad34b4c11d83710e3637e405189a30ab2499c40087fd0c721664342863b055e07546b48f41137e0d5c98d89c50c12459c4e584bd0af24d3a8b3c4c10c4a108494a832506424d54011826122cd4c6e0968f769e83165c1b3848b267a07747a04d6993461564933864f0ade27146b482f721ee15e43b1874b13961b743bd838703f6169c8e4837b1d294b4e11d83710e3637e405185990d0a24244d1857d1ad2271439c82ad0ade18244d185590afa076496985a30ef21ddc3c08f2120821c0c86592d7261b))))) (q (q (q (ReplayFast.packedGroup 6 0x75411d90cb26ba0b6c091809102e605640ae8f1f029e4a2c6cd48058562155c32387a70e061e6c79c87a30db6282c0ea823b21960a4c16d81f712f2093c0ac815d031e183413b80fd01fe365a3e0c4750f3a11d40c6c6050562155c323879b1e721e8c3aa86db0dd21f04404880b13da075411d933d052607dc0ee81b5049e063c0c647c1a41e1ef609187748f3b181415885570c8e1e9c381879b1e721e8c36d875f1026205c0ea823b21964d7414982db03ee04a405a825101261a9c363869d03260bd47184771a2ce1e6a38dc6050562155c323879b1e721cfc362c4711e7d022e04580030d8a277c30290ab0f461b6c2b282b51086211438d8a55091a07e46db892704c208cc0e981f7031e26441b3846508d2178c7a3471b8c4235d4238860521561e9c381879b0e7e19b433582c7124e091c7f68233031205cc519835d078635dc259828507511b1604580030d2e4d7c34b82b50d8a433c3cd873f0e3649ac4dd847107ba26cc0e0848322661db6091845a8e37091c4dd84710a1239aa362d0cf0f361cfc12c90b5056e2e3c09186c508e20f7422d847f26c20702362c247097e395a34bc2c3038114261198904897f08cc4ab4263826e2fb20ebc15d02b61164298820c8313115c0ae87648117000c30281d70a1212fc34b85570db640243aa8263091a4794860920f0bc617dc2f585f307d6022c0fc8189232a19ec1448535034a18ac49282372686198415a81d326f2296a0c4c1f90eaa18f4302866b0d8a247c85587a10ea613dc37484fb0a0a249449184f309e215c426b818925891b163aa8f6b0db60dbc11b82b503a6377a045c63d0c0a201c401897113ae42ac3d0875309ee13ec282850113b627742b88f2709ae16343b6808b2589098e3aa863d13162764310853312424d0c3308a5109f6201426085710c1a440c26b866d0922098c9c344bf8c0a12fc34bc7a3215512fe28484bf0e3518ae2bc85010c26139a25fc48d097d142631e8771219e1e8c3d3875f0eaa1c0c40d848d0a121ba415a823b1b62187416d862b03f2246c12387bd11fa1f0423a90f704ae248c3069103267a0f8c1f58d77032e044408b82768c571234403880312e2242c34b933d04b6065c4b34509891a1d547b58557046e15f49a186610b4a13ec28485010f3a18846ba87550aae08dc2be85a5076a198427d8f6b0db619ac31582370aae28c441f883b0d891e761da857d0f3a277240dc771219e1e8c249880593b218843aa86e903f2294c49087bb8b1a36f23cec58d0c551dc686787a30e3612343b8879d058a0b0c3dd88fb0f721efe15b90d08ee31c6c24687551ed61b6c2ab82370afa4d0c33085a50a12140440291950ee2188412f828b241637e42a18fd924ee1efa402c7550aae15f411b85a51ed61b6c334866b058636f43b8c2370aae206c40f89ed0d8b0edc15a81d30ee21a640fb86c5249d1c6e249871a8f7f080411b8661048e18bc734471b8eaa1ba438d87bf232a28340fc89548f7f0b1416189108e371c6c8ca8e5b14191c6e334866b058636f450646e98af236ca315cd2d0136062a25fc137241d082e09b8f1e83af000c38d836f097e075c249860508e20f742ab86450f421ca473087a70e061e6c39f87a30eaa1b6c3df82b50476082c7888d6108bd082e11d82b50a6214a49ae92d91f4a02e428491a083af181423883dd0aae19143d087291cc20dbc3cd873f0f461d547b586332686198411b857d041613ec28485010c5e18ac2d2845f07f60ff417680d903ae296c874898e897f1c6c1b780030c0a155c23886450f4e1c0c3cd873f07ba12fc374880508fe19b4253849f08b214a44be820f0c5e3ad24bec2d91c0120160918fcb1bf2091c47d82b504760b6c15b93988dd318142ab84710c8a1e6c39f87a10e521e8c3aa86db07ba117c298852906b20ad411d935d25b23e9405c85050a1218bc1dd82fb07f512fe302847107ba155c32287a10e5239841b7879b0e7e1e8c3aa8f6b0c664d0c33082370afa13ec28485010c5e18ac2d283fb07fa0bb41058f1108be11fc09180d91bf2075c4be90e91429082e2be83dd08e214c429683590415075e30e84fb0b1a13cc0d2857d1a5a00ec05981d70d3612fc00686a30dd11efe40281f90f7d39860168031080136c64ee81f912490bee38f870905f534b62c6861d224a13ca105c6050aae19143d087290f461d547b5879b0c664d0c33082370a1218bc31585a507f60ff437482fb01b61bb438582550e3a060c1dd80b304151d8e48f911112491c6e00187631a5a36c44b889850c0a155c23886450f361cfc3b2847f03f21c6a6d8cdb1131225ca72cc2c31ae937e612f82c32232482a6d8cdb1000534b6302855708e219143cd873f08ae25cc4c289898586396a3b1c763131234b429986050aae11c432287a70e061e6c39f89d30eca0ad411d8d609b6714047d24d2d8c0a155c23886450f461d5436d879b0c6634b43108db112360ad411d93430cc2074c51784fb0a0207dc3068a31031e1634278929509b936c6302855708e219143cd873f0eca08ec15a87a71ad31c0c6b0c15d05b534b64e9890b06ae074c96a89dd0b1a18746de498982460adc12c90b5226219b412381230c0a155c23886450f4e1c0c15a823b1b620b6a3b1c6050aae11c4322879b0e7e1e8c3aa8f6b0db60f7422b845f08b6) (ReplayFast.packedGroup 6 0x15b414985d30f3a2bd4306862d09f613dc3188ad90882123c7f490f1096613547a2479d90a2192631883f309990a6e0ec82b10aca42ac11987a30db60a6a290c0031026001a26cd075031e135429081fc85df15b431684d92316063c858420781161a043ce8207137d08367d782f723a9081e001808b0d021e7454888c1117a181400382b113be19243d1875f040e162c5098257041a21c457a860d03aa158c30282b10c921e6c79c87a10ea61ca43d186db0eea0a4c09481250bb2174c128887509f618c42239075031e07dc0fe80b70d321abc34480f705de100243ac1d50ac60ac41e5862c90e33ebc428c4fb09fe4b42106c5ad0ad20e1c57a8fd315f5081e30282b10c921e9c381879b1e721e8c7b5829112b6076404682931426093c1198fed02b6083416782070b0206949a48afa8f3b000c30280070562022c34089df0f391ac628583868d4712f4882462d8ad216fc314cf3109b1063622184f7031a0fea006c7290c0a18cc25d8faf05ee1e1431483fa800f022c340800d137e000c302800d01161a040038a59142642ac3d186db0aca0ad42b682b71fce256c0e982330537444c0fd400d800e00340458681132a022c34083dd000611c430290ab0f421ca44f182570ada0f442c4835d21e23fa417683fb0802110422180f5149e123c1d484b305fa052c7af400d801a001a0c4c62720dd00361ee800308e2022c2b683d10d021664302800d0c5a0ad432487a103121ca489986a30c0a11c432483d10ada062432086b103ca466c14d814b012e371470080a902b633fa358c60508e219243cd873f0f463dac1ee86b11212075e1198fc303ae057489046b188e22e8c97546a39cc244cc12f836f1d360aa42a781e523360e2c04b82ed01520fec67c8339007602cc1de462d801a0f740018471011615b41e8836f0b32181415b8fe7140a192474d87a10e52062440f8dbf0a9e07948cd838b012e0bb405483fb080233e419c80d901660f0407b84038d621c7a0c4c79b0e7e1e8439483dd08e21814091845f10860d5423f8391071604f417684b308820fea006c08b0d02260c0018471056e0ad474880030c0a11c40458681056a19243cd873f056e300c12c83dd0ada0a9432081230542117c16883551fa9001e0458681000e268c003808b0d0226fc0458681000e2654001808b0d02277c0038d610006022c34086050ac619143cd873f08ae048c899890903123f0a003cd6104ae000c045868113be003451b8a91056e3f9c1ee8939056a08cc0e985650c0a42ac3d186db03ee063c0fd87a10e5221d443886331f8602d413982710c1a03d454c840107fa12ec0c883350c5a1a7434c87850d4e001c350431589f6365a006c0030c0a022c34089df0ac619143d087290f461b6c3af8d6104ae003452c82b71fce256c15a81d3046607dc0c7827304e2183407a8af51f5e0bdc3178402801b000c045868113be35845028db110a218142b186450f421ca41ee8e610f361cfc22b87650f4e1c0c3a987a320121d7c3198189024e120c16d83cb0b1208e46bb84fb1f5e29842858a67097a184c3188785088e1a6c34586a30e1e00340c1831509d136c630285630c8a1e6c39f845702461e9c3818641056e42d440f9133234614f42a2854f03ca1d9423f818909060b6c7f6895104621f543e9862720da0f2c79483af075202a418d91030b7e019c28d4d9785da0bdc530856921cd35de38c875f046216fc2b48a6121fa0bdc0f7912c9ac3022c3408d61130535ce94a84d69ac3022c34089e301161a044f980030c0a022c34089df140a19243cd873f056e0964152812308ae284a696cf6f20c9281615a800293bf11d42388a9093b30e44970839293af0f0c259493385621e7247dc58f09e1211629785d7052520ee19d883a908711c4880483f88e24d9a41dc0b9254d207e12c908290370cec34e48178bc611aa368c1d323bd063627d82ed09ad022e00186430d0a000c045818d0926181440981c103f21b444ab90ab0f363ce4865812314091c6e0b28d108d6b1ad407b46d18562181436886490f363ce40468123102607040fc8a05048e12fc38d8fc28da311d40ec8813038207e415890cf0f461e6c3d386db1ed63ce4381808d0526048c1288a0503b20ac425f85651fda04a40fd817502b6024c8a582070d4e160436881aa90270ac43e0c60508e21e7632486c50f350fbe31883f11c6106360c686211aea063404580030cda0b1c12382c70c0a0fbc270879d0562155c32387a70e061e6c79c87a30db6075411d90cb26ba0a4c16d8129016a024c128817302ba1a9c6b986d1050206ac722479d8c0a11d43ce43ef8c0a0ac42ab86470f361b143d18f6b1e721e9c38186e90f421d5480486330f8211d41f7893312aa483c402c12321951f06302879d8562155c323879b1e721e9c381823b21960b6c38dc15d1d0d1b1679c873f05621b1236ac047009213e21f7c753097a15e428086130c5613942d185a10c620cbc11f83ef0f0a09440d492a30da91ba611b857d011a4c348a5418d8116000c0c686e88e0b15e49c746e98e36124c15886050aae191c3d18755232a1c143748a0c8e0b0ac430285570c8e1e6c79c87bd0e090636001808b0cda1c6c14882c90f8206343ce47c18c0a0ac42ab86470f461d7c87b871b05220b243e087a70e061e6c79c86db100a)) (q (ReplayFast.packedGroup 6 0x123429a853b1f3a472a9d8c3d107220e548c5835f2536481a9d7c56d0b763f3c2e053ad8922187c9d353ab878a0ea29a0c3b507211c561e8934109621c5481053a9891a43029d3c6731ea619da9d2cad708de2a129d1c50109fe270a9c4c2bd27114e8633f908c882b010401e8414a73f1ca43a9818ca73b15bc3ea535f85fa13c26a1c3f31a851a1e343935ea73714ec32d4c3f8d02124461f539983b20a4a9b9c62326e54e5e8188644a72b15ac3418658a71f0b8c18342999e423eb414c538d8b120eb26dec5851b793ef62c48fbc85330a64230538b86ce11aa9c4c60b0cad4e1e31c81d50ab61d728f6c5ff23d94e160bb8367091616241e58495075209fc25847158ada0f441a883490e2a481a9c1c46f111935ce2c28d72a70345ac6978369075d4d9e1e59366a6ff17fc2af84cea6fb123c25853339ec23c8c999537b890e2b5a37bd00b0f6a1bdc34983df0902197c2948460a6f3153c11653778ad61a0c8225375a11a194c2b589c2a6e70c9421f5367891612da69ecd3d1d754d8625a9309096d4d7e2d185a1261618c29acc0e326ed4d5e2c284f4a6830f4425b50ed891e43b21b1c09506c60e427d4c5711f524d040145355861e10529a7d0f70a0a13dc54353498a021e0a9a0c30107150636300818c8fa715a430687d2a66345d484e530da61a194a7b6c6011ed94c7624c836726623a0a904c58524114c6e30082f7236d4c5e2c2905a86470c8c27c40078c02001a819c4bb206641926b9c5690a1635ca986c5e308c935ce6b984f4a60706649815089a1121e3a904c56924113d0e0918f2e84573d0c11552f183aa0acc8ed9001052546de28291b71c613f4e3008fd2a5c3140427252df8c223f6a3bec77d25ab3cdc7db4b958c020f6c5ca52d38986145462e48fb8c4a23ea0c6c3db031940de2c2862520b53dfe24390368dd73cdc22d44538c6a1bac3c284531efd084604e821087df141425d86110c6a18043d887af0ebe1d4c1f78784a547043401452678c160af432a52098a1616f284cc2b321324422902c56909ad478e0d98288a3c30a240d2878886db04d41b6846c8f1313fc3c450a1a22242848f844eb8afe13aa82dc61508860f6c80787530822416c27b51db8566453a8eac47520f147360639090a377472418683470b7d1b5e2e786d6a36315ac33e86528fa71f543e95187868e0ea28b1cf21108a1dba8b0c54f08d544c63089056a253160c7945125806e00d413c51218c16470a88cc1231e3d445e19286230b1e484a882d10526a10aae15585ed0cf5444e3d29078a1c31614870510d87ba18dc3d0879b0f0a1cfc127912908ad44163d68fad090a1d92881c4d320a243da87ec50b222143a61ee9092a1cf120472950e18a164c5c26b5093825a1214886845a8fbf157c17b83570b0e15ac3ef847f0eca1d143af871921263eba858d1c9061a0d1c2dd509389f6476a6a5cd4b1de60fdc76b50758b1241be1e285be8a4f18d42934f878ab63e1a836c4812149415e2c18f88a0831e6c78584d29fab18947804fcd825a12143784fc38af6155c84e4f6d8a0a38c41f986309ebf08ec8d94f35825a432a2edc6f31e69149e29385db0f0a402c79ac7af23c514be79a87ac8a4f14bc2934f4b856e3f9a7a3ccfd02c637ea79fc58b1f993cc674f8e9707ee34d2794c5651e4f0ad484e4f0586963d3a75cc6111d4712148524e9b838e091274ad2df1ca93a4609b90b49d0f140411b820e83b701a40ed4e8389323e8a73cc2471d1539962b98e009cb70adc88d4e458ea613da700c2bb0cb137e609b8f049bbf110c75c4dbf9d4e33f40b58d7e9b670f6c30a8db29b7b142c2df4db3a01e110c2094db1893207e26cbc56d078a461a209d1b10825300e12c82b7180535de7df90aa9ac30d741c74d31868e0c3267fc0ef25e204e267cc2af0525305615d8fe698070b145c74b958c2a458427b4a05846e4e3245ec34906191e063bc87770f023c8482086e98e061ba243ac6090ade137a438c12d08ad2146119857d0b491f5601c803709bd1e76260879c8fa74e24698479da15209641f290ef1a6204cc0cb906c8ba713ec88845ab87ba424a18ac7bd0545001e1ed8b948007001c00182a2840f0f6c870408b82464352001c12300064354003808b0d02081c2c583150ada0d8472785ab132a18fc09b81df240916ae31f852110a63d0218ac00301161a040038207062a265409b913313050c5630290ab0f42148451b8315092a293a18ac7530e52110c27b8315216d148609b84d983be207a103c08b0796001c0458681040e24ac3ea87d321a20adc48442078006022c00382b50c0a081c2b6836107220244177c565215608cc0e98f4b0f45081e001808b0d02001c30290ab0f461e9c36d8703040e265414dc1370545081e00182b50aca08cc0e981fb0122001c31f808b0d02000c16d8173040e28dc1678475182a39ac2d885ab09164b740c54207826e0adc0a9400781161a0429089bf040e022c3408521118222f42b683d10006001c158860521561e8c3d0879b0db61ca43a98f390536256c509825703aa1594428879d052e0a4c09481250bb2174c1288631088e21c457a860d09b20bba438c75f0dba133411c916290a3162c27d885115ea1834316479d87a2256c2b281d50c0a0ac48558a1304ae162c3cd8f390f421d4c3d186db0ebe) (q (ReplayFast.packedGroup 6 0x2e3e308912896130b4c2d14adf8cba1e62236c5e50bc60adc09b82a90a9e11b254bcff923a9296e2c391ca887b160474343158c1a10f418a89630f33000c33ac5dd1fb90c5621e8675062a000c3c34315887a1e640c185650c1a44ec18a8a6092c315b479f46758f3210f43068a1b087a17742ca80030ce91e6621e860d0bba1e644b08213143525860c1860d058e29842b2831583060ac430685fb0c8e1e6c79c86c5062a2bd23ccc2c1058a286a21ec1830c1a17ec308843d0f321484751861115de254e2bf8f288f3318440c1860d0bc61e647d987ad0d1e47544a98a2f1d46232c52849538d1e20f68ed81828f33178c41e82b126662bbc4a987ad1e421a3c8ea87991e862a4a4a9c6110bc63ecc3318b8f15dd10f630685e3030625744b0843d090a254a21ec60d0306178c4b0847f218224c423a85fb0879258630890a51ff6254c3d6868f23aa24c4465c48b21811bae30985570a0247ea296c5570c5647cc32244138bba403c2094453818602a20c1c60d0c162b042ee8183161a084e0018fdc8307183430586eb15e62b042fd821312c2160c30893510f5e403c3d88f6b220a2a5c242818303a6401c04d816514b6081c56f4183890a184434893510f5a3eb43d78753201e1ec47b59105152e0f74465910108c214c429185290a5a114c80381830136027452d8adf0886104492d84f694b70f0c24790ed1d820ba45828b09061e14047d042138c16183410986eb15e618449a887ad1e423cd452f82c10c16183450c46eb8c1a182c30882130bc62e3c33187ad1e421ebc807865d119a233c3df8a5f14320b3c3758adf0912201478c46eb8c1a182c56085e50bba081c081828d119e23340d98e1e842718343058a190426183430586111582296c52f8e91216a0adc7f38af3024625841ee9057090a1baa52dca5b0c16084c3068ac10bc643a45798b8f1d76127c2448eb508862b7a5c7c47f2075296e75e82138c1a182c50c860d0c162b045328af3042617743088b8f08fe123c56f8a5b26a12e3e2428ebe94cb178c7924a53a70a4d9a109c60d0c162b042f185e114a6084c584858312c229947928af294cb11bc54b856d06ba3cfc52f8a63855e4cca109c60b0c1a18442ee821315be121c32f8a1914b736cc3d742138c1618345298b090bca296c52f82131431296e87c8e91056e2e3c29e85450a9e2bcc2378a9707a20e44649848f0db1084e305860d14a62c243088f890f621b6c7b590090426296c305860d14c608cc4b04a638bba1794145810b05120694305860d119e23342c581af269640ac58284e709f641bc2df8a970a7611bc7ec8af294b7182c30688cf119a17942ee8289051606940858f8112c2162c0d7934b20562c1473384e709f641bc2df8a970aa60dec15781d503f5084e2d882310c223e243d88f6b0c16183446788cd0bca17842ef85dd05120a2c0d2810d1f02258410981b31f7929263d887af0ebe1d4c5244a5393ba182c2cc8684947f2afc27f8ac494632b2c2828ac093bb17746ba498f87be04b423049258cba000a0f5c1eb0701063641e8a65031a15ac34186530c16263a0c6c18d13ba299c531857b124a28fc33287b10f5e1d7c3a98a3114b629263088f6c946320f4532856f0706263a0c6c83d14ca063451890d7131d06364ee8a67124a298c96f87af0ea61ca43d8875f0c2220f45328a3f18ae294c87b8a5b0ade18240c684951491315e4ee8a6714c615ec4928a3f0eca1a4c3d9900c93bb20f4532867f2712263a492c83d14ca24944ee93c0924b249453389dd890e1214524849514a524967ce93cf14a521062c983a8907b315c52489dd2782121c30c93d9146228fc8528a53107a197c3d6868f219d20f631f883d108215ec2c18a63124a15b47a049dd98ae292451f89dd14ce121c30c90a514a6122c51f93d91462315c52489dd14ce121c30c90a514a6483c993813f1e592776249919113b9315e78d93c527b228c48f28a53090a28fc3cf87ad2216249478d93c3201a123c75f857718b2315c6f44f1ba7b228c48f28a53147e4f042428f1aa7b328fc8ea879b0e7e4f645298765090a120c5338a49000640a29eec3a927b70d0c19353d9947e47543cd8f0b06ce28fc245849508ca29242f5935314ce000c74153d786ce126423253d5819e09329e9c08502714f4630190aaa79f120c8148a48a79b345c0af8da0a78715b42b88a6314b615ec30190af2019063622191ed031a296a824c48120913c6e1ee93c31e354f2e0ee8ff6a79308dc16d53c78cca1e7c3d653c5a052299a9e1c47508e228c48f28a52a783000c51f53bf8ad615b451a50898c02155c238908909ed4bfe06292ff25b94ef60be925aa7773a1469983f71cf51a7e06c869ea7731094174506f8ada41ba1bacfaf05ee0dd29dbc003210d4ed61ae82669bf337e43c853b3890641227efc3c50b123f7a7fac1df1fe9444e3499112a4134cfc81890648c5315a4904850b0c51414e2b69052a737035c93d533b86ae1d72969c4c125a53cfe3208f3ea24318ec8904ff78c7e3fda371c63f0dc53e461e58f909b7b15a46de51398c0e44e2275c61709d5475630291d49fe315b47f84faf8c0e3eba986c26126753e7633f8f9c8f230aec09b82a90bca4e6c3c8519f807e467a8dfc5ff237d4976017925c9f3b12347ce8653261a17742a191ca9f3b) (ReplayFast.packedGroup 6 0x104c16780a308420c3c48a874b01b60e1c27d81b904021d4c2fd85e5225618c43d68f2117be3adc21790cb1a36138431a84bb00620bc41f983f10f0a094c1289333117204a434686d3035a394237cc611013e178c305902f201e19741488413059e028c210830f122a1d2c06d838709f63ebc89587ad1e42125454288051e5d028e32e829108260b3c37c809f0bc6182c157902f0ea617ec30880db09fe18c42208f830afe139418784f70e963f4c33187ad1e4217740518eb72077123c21a4eb79ec22b5a051c30f0c162b940518a8495cb178c2ee91bc8df3182c2f182af0c22198c3d68f211ec24132209c60b013e0abc817874b0c22036c306903b20fa1be420990a115ca12248f28a9d05ee3ebc758862f061a0d2475b46f98c22182c85086f915f142867c180db0bca17748f0507d8c2240ec04f902f0826178c3058611055e197c3d68f21205e1d4c37c90cb02464e2c837cad720db123c35a503b855e15fc30585e50bc64ccc81d934b209b3c9457c503b8b063c944ac502f8f5e44aa7ffc48f08713e461b38f908827110c1ed84129f030c949d24f6f9e4a28ea04fcf4d013d3db6879904a813f027c3058a430c16178c157933311133c9455c46cb8af63e9a222c0db0ac218442fd85dd0b06074c3489007034a027478084fb0a1e14343188d1b099e1b2c19a869a813f182c7a688890c22036c25d85fb0bba44ac3d887af0ebe3dac804900f0ea627f47b689450b064d145658f6f158e16142b08f1703a61a441aa9007034a026c04f809d1e0213e47c884fb061e0c9455c8631099e2abc1ac844503220f7c08284169edf182c06d8f6d128a4d14565861109fe160c25d85611e2e074c1aa9007013616241e58f5a9edb036c30585e50bba084416091e1158d3d3689587ad0d1e06127a1c61125be451c8f64695831a29a42c2905b0d293cb6158904a9a7f34fc2664f1b86ba16241e8856d07520bf47f441eb8a6207aa783d373064a42ec8a0810d1f753aee2388f110d264472743c61920ad11b6245846c9cb71994331852b22b9392627c851a94b71a0452d4e358bba387e3408fdc9c3b0f4425c4db38d02392a6bbc3c506ba162476083a919260bf47f84d3f85da3fc2696c6191e0d31661ee82f708de1002365c6d30d9645c235dc0d70d75315e2f085df25d52e3e2f185dd26c610d2570c5151dfd2b7e0d28082957b1e6c785866494a3178c4654953890a3bfa4a5c61920d914867e2858f0c1a178c2ee848f23e20c9422591410a4124fe0e9883d846a4b5a3b5c483205d1b9e23a8faf206219321b6c4711a5906162fd90aa8307197410940db8c1a036c4fb860d01b60db451e86e715860b0c0c2893f03060adc72d82b50466395c34082468dcf036c3068185127e060c2fd8b8e86db0db406d860d030a24fc0c185fb0dce2b0c158904c8dcf1b9c06d860d0ed604b4559476b8dce048c2f1849908cd1b9e06d860d0306061449f836d0dc70ac4046900124d90db62b28182830b036c306818506da2b0c16389dc86db0614306818301b617ec1b68a3d056215949368eab0f362af4785842126a60c9455444978b161b8a1b6c611030a18340c180db0bf608444a98abc830b18344fb80db892e1e6c78587a10ea60db40c286110306036c30690570cc611fc35a935312951ad62fd85e32141148627c84f1242606c428f44978bf642ac0c1436d830617ec1b690aa84230b04108436d86da036c2f2849705824d2a24bc60d0306036c0c2836d0f423ae42c885dd0d6a125c2908ad08d6b1254505436d830a18441b6847f21e60614308818306da11fc852860d107a122c528436d81b606140c1860d0bf60db4855838709f618442f187a10ea613dc7518fc51e4a2b421b6c183030a036c306836d14061ad43d793528d6b17742c88497890e416a1b6c1850c22060c06d860d0bf6178c87691f1222227ac22084fb23f247520c2c0db030a0db400190b2887b0d140e6851e86db124c0c243158bf6177470e905b0a461e84322426b892e11b20cac58f23ed06163068a1b030617ec6bb860d030a000c0c18195059e0ad4135428588ae09b67b791d484d70adc46b88d321a22bd42388ea4832b183406d81850006234446a84e10306179410081b908420b0417e8a61056206540ba8bdf050a0b64135826d2776087c86a815b259909ae7248e9f035a111c5ab41958c1a060c0c282c114c20ac406d85fb0bca0b6c1188bdf215618340c181850582298415880db070e13ec21081b90b22000c46985e30bba1e843cd87530d8a13dc57a8ae1085e042c086836d064607741b88195045a09ac7a680c31bf508462f285dd1ffd061630681830006061453082b7056a3a4a0c2c00303060ac4749826b04da38d469f92f104a2094c35a819281b7060c06d8611062a17ec89440db95be18340c180db062a000c10085e3030a0b3c75e418588e23c9457a40db95be183446b88d30306036c238818481b72b7c3068003062a2c1c2c08613097a235c46981830c6617ec2f085df087a2c2c83e87a301b6110c57082b70f7e2bd42c4848f1d2a2a642b183570ed6443206dc60d15be235c46980db030b1efc57a40db8bf62b7c3068b070c26060c18a907d0f421d4c1ee872907fa18c41fd83370c661a8c3d18f6b01b60a442c088d111aa03dc35686b30dce3f940d381850421)))) (q (q (ReplayFast.packedGroup 6 0x277a0ebc07b0bf609ac53d836d08da2a441ee90ab0f461e6c7b5873f21f61ad410881d712710db6135807b0d1a048c135807b14f6036c1b686b580f621cc43b8a7b0bc61774421847f09062a1c4368eb703291a3609b8a9084d7036c35a826b0d1a465423f90650f361cfc37388428d1b1ad42c6807b0bba1a3424880030ce51a3616188890d6909ae35a868d058609ac444c9e70c2a110c2c6807b01b6177483287a10ea6416c8f6847f13de000c725426b8d1a0b0c13589e88d1b1ad42c680db0bba465423f90650f42416c748868c8d6b1ad453887c91d211ad606d86b50f930b0c4f246b5a32a11fc832879b0e7e1ad4373c12321691ad622d83df093629ba346c49114f901ee532807a8703184471840a381463eca03dc07b090a1ad403d847f0c22036c30585fb0bc617741c088b71176121c56b8eb7143e2be21c0cf4d0b0615dc346807b090e17ec06d8b090aba1ad423f85dd07021b543e48fc5070e2b5427d8687056a1b9c53e43819e9a15fc294868d00f617ec06d8b090aba11fc45588af15ee0ad485586870f462a2c38c82f708ea1b9c1c0837f0a0e02e481a47c992921f2475b46b5911218447ad891120ae1eb434787af0ea6036c9a2807b090e1214346847f0c1a182c35a8ad715aa47546bb8a7c91133d6c488807b090a1a3406d860d0bf63ac44444f5b80f612143058f5b1421244603d848512213d6e03d847f090a121c2fd86111e5215fc506886d14013d3630885fb1e5139462218e509e8711c48324eb78bc614841e58f069d631574100847f0c22415c3d887af0f5a1d7c3a9868f20ca4754524864909fe2a2c6bb8af6911301ec23f861101b6182c2fd85e30bba2be4243905709fe222456b4e7985624272728c2f723aa417c85b4e31a65647b25c7c4ff21292c2682093352095294681891d4929f040c9aa4889929e3e82346c68d056a299444480db0d1a157403d86110bf6412c3d0879b0ea63c2c82b893d090224ec8368eab12812226532807b08fe184406d85fb0bc6177434a886d1112287e27f8fa11f66253e18787af086a1d4c84f4889890a2ad2436c5970c1a178c2ee86d523e20c948888fc50896113427c8b8f0392004c942851f205602941744695890a121c553468d80f6182c2f1848511111a1e3068f1a888b1d5458443ef8e7e429a051d0511fa5027e99b909a80f7028c50f868d013e44ac3d68fad2202048c40f85450c1619747a6807b0eca43ec89983dd08b214a41aa85310bf61ebc3948e610ea61ec47b5875f01b60f2c75b886d126e11148038a9d013613fc7ad40a380f61a3450f8f4d0146027c306860b0bf641341ee87af0f5a1ca47d6876508b228d49df835507a23c6c1c5848f05da437c526407b813e1a341ee8a1f1e9a028c30880db0c1617ec34a884b108e29a496f85550af614141f787b10f5e1eb43af87550ea63eb471884cf22021164178817f00f6037c3434695a256027c3468a1f1e9a182c3d68fad2202048c32e8685056e43ec7f390731cf11a3650f8f4d0146027c06d860b0bf6177434a8a510d1a44ac3d7894f0422164482d8f6d14221ec43af90f7140e47944f84a5194d2295c96f8f4307de1ec43d784430bb21d7c3948a4d041a479451a468d8c1a1a5428a8f4d0146027c32e80db0c161a143468a6914ae14147a18eff08861224526468d8d2a44ac4a7912b0f621d5406d868d03821e262bd8f508d1b3d3406d860b05821a347af8b0e8d2b3d3406d860b0bca177434a912b0f6229448048eb115f21e240d28a110512394416089589d63182c7a6912b14a21ebc3a9809f0c22177498b906e94a311b434ac5991e9a028c04f861101b6182c2ee8a5714a228d433187b10f5e1d7c7e98faf09f61a52728c5830f5e1d4c3d890091ed61d7c7a6861101b612ec305856103a63c5c1aa846d117222d4222900715f2026c27f84e5061e16241e583ac929f182c06d809f1e9a253c05193451ed9253e3d787530f621d7c4b589590a0a43dc27b893723ca253a50fcf4d0146027c06d860b1ca23ac47b68f4d01b6027c728860b1d62239447480a314d2287c308865d0bf611bc55082b71fce25ac2c1910b0ac2074c3d887af0d0a41cc123875f1ed61d4c8038649013a0f0c28383bd1d013ac63088663205e3d3404f80db0c1617ec2f185dd0f621ebc3af82531d6241f41b7846f1f5e2be427d8585262e3e04278507d8bf6036c04f8f4d0f5e1ec43af8eb1205e1d4c308860b0bba3adc54e906d262e2a12758c7530c2213fc758502f9e9a028c3058a6514ae40bc826c61126a140be3058f4d0146036c04f8e510c2217ec2ee87af205e13ec27f8694a05f1ebc3a987b10ebe3ac62b08648943f027c7a680a30c16178c758846f143e3c9452b4a1f813e3ac42378a1e9edb29a447388eb0f7e2bf2758c0db013e39440e08f4d0c1627c47588eb787a215b430685e10bbe4bac878835d1fd2077c64982fd27193ac67a680a30c162782728ca4925bd287e7a6860b08da284237cc31f07511a367fd90a10f5d104e857866284a704dc8b0881e8147184406d82af1eda0abc148809f0cba036c306860b0bba40bc3a5875301460b349998a1104a6281c22184f71e8613fc0e09317143d094e8f2848913e23afc17b8faf1fa61a1475884fb143e16149af40a38df2184404f860b055e40bc807865d0522) (ReplayFast.packedGroup 6 0x1e8c3af84cd05ea4cfc01787a10ea613dc3aa80df00f61924129816f041e168405f83bb04aa1c7c452869c84ab0eec38f90ed11c21a72129c7a10ea6003400784f7042601ec575906d162105be10987a30ebe1b6c3d3870301b6157400685fb099a0bd400787a10ea618c4319864907e240cc295816f07ee1104050933f031e13dc03d821704a628248768a2084a715f4109807b0c1617941298ae712a22f7c0dc928b0d0a34aa129c57d0aee01ec2f185dd0a420d7424783c311c6237c4b483a9075e10e41b8831f014e4a8a10bc07b15d62c442908a2482df036c006933f02fe00bc2ae803f03561b3434582b5047207ec05a82da801f028406d855d001a17ec3d1875f099a0bc499f802f0f421d4c27b879b0e7e18cc109807b0c26192431883f1206605fc0b785290af223bc57591e515fe117c095812d024e003c12a416f8bf6036c3d08753001a1e8c3af855d0c261924266863108820bd427b87552012037c109807b0bc61774272830f02de168481d8aea82df184c00687a32012139418784e70f421d4c2fd86310882036c3af933f0f361af403d85e30bba085c05980bf017a083c5758435087611fc081816e842f00fc017869d24ba1c7c10783c08143036c2ae800d0bf61e8c3af84cd05ea4cfc3aa900901be084c03d8aa301422a7c30985791ec6168c2d080bf24b9084e53282170c66084c006807b01b617ec2f185dd13be41943d187a10f361d7c80487530e7e3ebc99f84f701422a445438a9f07ba184c351863102fe11042478435061e139427485290b0206a422f86cf025a049c35042178426003403d80db0c1617945528faf0eb21cfc10b82531602115c4388123210629b2129c5e304a6084c305807b001a036c5528faf0ebe1e5427b8aed04ce183417e88bd15c9099e06d800d00f6182c1098aa51f5e1d7c3ca84f715da3f6406d800d00f6182c1098aa51f5e1d7c3ca84f715da122400182f71db23c7c13384b71c1e0e640b18d0484cf01ec3058a6d027e0abc74b42178c1601ec06d800d04262a947d7875f0f2a13dc576854f042e3f6458042178a7a084c2a2860d0c1601ec06d800d154a000c8588faf0eb21cfc17b85e10bbe115c3b2887102d229b48228d0503be4b72109c3c504260bb462b854f03ad084e109800d00f6036c30585fb23ca085c57684f70f2a1d7c68d4217a3ca003403d80db0bf6178c2ae84cd0e961d7c3d08795209613dc86682b3149d084e62b854f0a8a15b4006807b01b6182c2fd82131602230c2ae8217099a1d7c3ca84f700062b641e883150722414c04b8fcf089a05dc70e421798ae153c2b682ed04cd084e109847f0d0d084e1e28c570a9e15b400680db0bf6085c2ae82131e85085e1e283dd18ae153c2a2856d001a01ec30585e10bbe000c90385c11d2a073c2478aed0886185427b878d0e42104418783ad042e4bfa109c7a30ebe4e4426641d78ada0e2a06fca511f5d003606d82130bf601ec0eb859101be028400684fb22224ecc558400d88e6141c27d83dd23aa39443d087291cc2003488888a481bf13fc2838a9f11c22374564800d85ee0f74237855d23aa0a143d187a10ebe1c64394800d25d244b462c80df017241da2c8c0db09fe01ec2c88a6515f516462c88a65042602840eb84fb00f6036c8888e5115b1164603d85e308db3c9455d421388da084a18ac003240d084e06d850500f613fc588858f09f644445758acd03ae084c57f847109060c52236c46d09f601ec30685dd0ada161478083d109e2481c2df81c705fa000c1ca80cb048a0e1c4ff446d81b613fc03d8ac90a0a2c4427d80031fbd084e0eb80db09fe01ec2f1821315923cbc09190cd21aa0632109c5e31e5e048c03d80db0a0a177427d821309e216142c8896d03ae15742f190cd0dc629aa109c1d701b6141403d85e3042611b4566468d8c2a2452236d0cd1e5e022c53542138c1a0bf41b0856d04cd075e2ee860b01b601ec2828b1509f613fc5898f010b0a2b3c2f18003240e075c55285bb0b8614ec109832322220ebc576847f088618548514323818a086c74d421388de3c9458041d781b601ec305850507962c52050c07b01b6182c2ee81d7042629ec55280a10646084c03d80a1150e29ec0eb8a3713e6036c3058aa50aba0e1c27d82b109ee3fe49364323946e27cc2ae82b1059e11b493640a180f6084c3468a9103ae28dc4f980db0c162a942ae887310ee0ac493687a30ebe1ad4050893922321b8a050c0db0bca17741c384fb267e063c1b88bdf070e143c210834503721614085810d00e20c8c12180a103c208b235ac0db00f6182c1098aa50aba075c51b82b124da1e8c3aa89f3154614143308fc512711a36109807b03ae28dc3058aa514f6036c7a1812d0f361cfc35a446d950e0f6c30a84430f461e843af900f0ea64d3c27b8aa309f61614278894f1e05084e109836d80f61e62109c1d71452036c109855d0b1a17741b68a71091a472c8ca868114ee1414158926d0f461d54330892d058e27921b6c5dd0b1a1b54236879b06da215c23f848314de3adc4f2446d83ae28a406d8f2d04250db60eb8a2901b6084c2ae85fb1e721cfc09690050a6211842ec901484d7048c371421380f6182c2ee821283af01ec30585dd03ae2a94109c21314f1075e03d85e30bba075c13589dd04261f22135ca7b04a6)) (q (ReplayFast.packedGroup 6 0x25b40e28a9f25a50716001853712da071453385e10cb60af44d74ae180062b0a398c4ed0e612a8e62e8a9f8a0a1304261936894cf1304261868518ba2f3c5338c2909964da2533cf4f068e01a40378c3d049a293e2cf8bf6941317d42f082770982130c4718c5c838b130426381a10982131c99181c493bb17a42fa821f04360a220e2c4c1098e06742fa85e1141209d48da89dd006e17a402c81c50512293c528cbe1175e0b4c5d64a4f9f3e04ec0a3906b014e0b3a518c5e90be6129c2568434941325b45048a1f04762fda50fc4c1098e4c8a4eec2b70a9217d42f082a90ee6277409d8c0905aa2f024eec5370bc2196c342496d92da25444ee4a09857a1a124eec4c11616130c48a8b1092db1304261851492a3000c566494f8a8e130429b84c5068e0e44185493981d2491a48ac4ff18b924461a88518921b2f8c16c8bb0879314fc2a3806d0792044418d83ac91df163c192931491c7271427f89ca91970d3480c48af9bc231fc0f78df49157159493648a58a6a4bf2444c34b258d2216158864a90db17742f18720908711cc3e4cd131b3a057c71146eb8bfa1baa2efc3670bbd1ef62c4804900860d747f747998c263e3a2c6c58d0c3a1b523cbc05700b6113a3cac48f089d0e5e2c4853b072e16ea3c0c343110911163c085570af6134c22287b08f03155c820926c8eaf00dc944473b83a6401a390c045009210fa373c29b0dcd1bde1e183948dcf1b9c5358495090e292a377c62704c217e2373c29b0b2629044928463a63a118c792435986b21182367c409081a368235ec0e121b91ad602492aa8d430d741c28d668d2f048c98e4687891e0f0c258464d86ba0f0c1d64649856610f60ea8583087918ce30c86f68c1b15fc0ea85671e29182e23990788bf7056c68045df8b260eca2d3c341064d16462e686468aef0f6c30c852688c717ac23186728a4306dc98a44e9812a0e4a268c4d10e961e8482544e78986130428d446d8aae15ec22fc1d5056610f6377843d0b9a45ca21ecf890b8e1bba1f8c5570c8d0dc6239864c86db07340ce431f801a09d218acd7f02be33f2179c1ef163d0bc632787970b450a1698e859309320a7433c426780fe00a212ac63f2699094e0ea8cf8847b17642e885cb0562085e8ba93312632191a109c00d006e00d413b42118ae2147a107c19702df208427c843d09e5036e3bc8a0480f70d749d5400d801a0db4107800d0bc6177403d8fdd0d023c9455b407b81b605bc2ae807b056249b43d187552686083c2f182111e4a24f2108c00d0926083c2f181f91e4a27d203dc20f00f6178c7b7420f8422083c03d800d123a124c0fc89d4842304b406d818502dd083e0b7807b001a036c2fd85dd041e3f743408a41268642b43bc420f81b605bc2ae812d0dc5061615987752002412a0bfd0b315c105be00685dd1c3e182c0b7894500f6290c06d860d159628c42aa8a05055e1e020b7c60b001a124c0fc89fc80f7003406d85fb180605bc0bf8185058601ec855418593ba00320bfc00d0bba35d400686971c6a00320b7c60b001a177472c89fc80f714143d187550cc22432007d0ab1f7e3fb2006c07b001e182c567800d148a0acc107817f02de2aea0bfc0db00f6182c0078acf1ffa412a0b7c00f00f6036c3058acf001a2914159904b0f363ce40b78a7b0bc61ef4797400d8bf601ec006800f0c162b3c0c28acd02de29ec06d82b702fe251c2ae90ab056a0bbc3d180910ebe34fa0c2c07b001e0614107c1d503a629144a382b702fd06162fd860b01b601ec006800f047606140b78a7b159e0ad42ae904b0f461d7c36d8755099a4d742d382ed01220ed46b0418580f6003c0b78a7b0ada2b3411d807b0c16003c567816f14f615b456680db030a2914159904b0f461d540ea855d001a17ec2d383b50db9061603d860b001e2b3c0b78a7b0ada2b3429e80db0aba003415b881f02fe251c99682351f56168c176877b07861d2c1ca933f0282063c138417f9fce27fa0b7c16f0f1e1a3c0bf416f80f6003c0b78ab10c162b3c2f1817f0f361cfc3b5846c82df036c03d860b001e2b3c2ae800d0bf605fc3d1875f20124dfc26682f3001a17ec202800f00f6178c2ee848f02de2b2430986310882112421a873b061e1b4c27480a1256105fe03d860b001e0614567416f80f6003c448888f091e3adc4ff40a18b021392007c60b001e01ec050844315da111c22080db04262c542aa88f311ee00342f185dd091e47c421a8b13061e184c2bc84e50ece3e0c3ab877b21ee168c2d080bf2341028603d800f0c162994580874701b6084c58a855511e6003425d85fb144e02845768615090613dc5ca931b236e1e543c68aa505da0bd43af90090eaa1c841ae83c31fd2133c48a83950a6a05fc1878095012e0eb46498421162615e47b185a3047a467a050c60b042601ec0078b1501b617ec24785211626184c2bc8b8f263646dc1878aa505da0d741e18fe90a6a0ea2007c185042600343d0875309ee003c10b816f0ba2003c050800d0f421d4c27b879b0e7e084c12a82530bc6232c2be8529041e117c108852908be048c2be807b025a43b451089692266299a108c07b15ce28244a8812d0422293a107c07b041e2b6212ac00d23f9094e03d85e308e2083c7928ad8841f01ec8f28afb0a42284a0b7c00f0142036c2ae800d0bf6) (q (ReplayFast.packedGroup 6 0x2ebc1988ae591aa3072551caa3184e18bc61084ad18512a8e26084c3247630a254fc4af1851289610f85b9048d278e055823917ca278c5d980af016a30345a38b271443087c8a449e38982278c5a380b31441278e26089e3164e02e4510cc1f262212ac257921893c725b41e1916a92db151c29b838b22d524560e785b50a3120c616c8be4905b14dc2f0865a8cab02bc05d8b4286db2f5c0ac815b16710b2e2d18f9707e100be29b85e106da194c017836d0caa0b2c6048b550982286c2fa85e1144e25b427d904b0f461d7c99f818f160e260a32ac36d005e20bc41985370bc20ab432a89e3144d0b2e1b68c09005e0b2c5e28a2685970db401784c31442130450d891506da2a8c2db84fb005e130450d86030aba287c5f18231105a20c460d8bcf17ba412c61e817d0f461e9c3af8703099a0b6c19980bd0d361b4c0d4820117fe0b2a4f9c2d916c10db601784c114362f1451389f309f60db4156904b0f461d7c99f818f0c06130c51088330bea17845728a9f144a260c13b814916ad2f160178bc906d92b962da8ae486db27cc01784c10bea131c2f0836d04e6260a4f9c02f098628842608a1b09fe00bc4f98a27178a2f2615e8982978b00bc41985f50bc2301c5e482d3178a09ca4f9c02f0982286c2ae860317ea0ab482587a30ebe13344f9802f0982286c2fa85e11e3a260a4f9c2ed005e151c29b814d189a2ccc1c9837d13e52ffe15b898297eb00bc4178833180e278e15881c513c52f8e26184c7038e06fa5ebcb7302ca2cf24b6c53f0a6e16f44b64bd1806a131c262808501c600a2572cae526d92f263fe82af038a26525e2ca1f17e92f065e08bb497872f0c19e833b18692f0e8ad8c4497832ea42718bbe975f0cdc19e8c2097272f1c9278bd2971330742658bc896e32c9c59683f716312c268c08b5a92d32f845df490996122faa0e2c5490bea33e2017c02f038a1a0c484490d86a210ca484cb0b005d10ce0e784e685e707cc5fe42ef964e0dec60f4155975a07b45d740d3972e0b645c8402f805e05544b48a51248a034c0e285f5098217845ab827705e602440a282ad057e44cc4e289d11212180c17742f392d217d42f081c501a64914017815516ae09dc52882ad0982130c15f82f3175a24344e289cb13a20a74160904b086624243d1815b0b023dac39d4b5794a200d40a6873118622d542a3853705e62fd459285b307222fa41bd8aa513be29ea179c2d905e62e9a504cb711676057c5c8443397262e5c0f78b1c82ab00bc06981c502aa10cc5df85b5178110ce16a843282ab25a492285e90bea17840aa82bf042609dc0a180fd029a41ac4ee8be291c3071c1d0415582aa2fdc01782b71412246426089c513a22384048814e941349142f485f5053a4b8c144805d1d3505569228549058244cc87c87fd25c500be4b484c3098e055401781c7037a28245ab813f22652d5e2fa85e1057e2c1e0a48276941307140aa896901a617d42f0827313a20ad4219cc070b6a3022017c155019e49140e285e90bea0a2421982450bc225a42fa81c502aa17a4144924517ee04642198a0904e6033c10089dd1fce1ff4038902b005e2b8615a8a31855e29b2017c329245a2f145e88b4517fe00bc0be81a901662d5a504c0cf0bea17840a48277260e0afa219c1730a9213040308241059e4b8c40f89c513a22424301800e82ab071429b90450a92282492281c50bd214fc2a385f512c612bc253843305120a340aa84e700c2019c5188b891f3e0ebc053909105520b3a518c53f0a8e130c26292990751055625785470a6e01a41a2834b14620e2c901928b003a03a404c81548867129c2a384af038a258c29f84c1086528260e2853f0a8e13045048ae112c612bc253843388660ea2570c5f50bd20a24504817312d217d42f0814904ee0afc8a682c114ce000c00789469413071429b904492d3034c0e284c1098e287c1b68c43177e258e29f85370b7a12bc2df48e18c06242446ec2b505dd235626184c5084e0c9a468cbc309962f4a069c4fb038a234406985370a7e3582468c0d3098213ec4688ae12431234626080d30986071427d8bf7160e140c62b811b11c2235480d8243056a234246ac4c10a7e14dc1a68ae10b75234626184c1160e258c2c082310bfa235446882450aca42ac0e980ab0f461b6c7b588dc91c308c426184c1160e17f446a88d1038a09044b18565056a42ac17781d30b021e8c00786db1ed602d446ec1f71efa454492740d398ae0714261855d0c06359c11884ff11ba23842838a1f1c3a0ab493687a30f4e1b6c38180d30482071c4b482ef03a607dc16d84cb032218bc05a869b0da606ac5e9932117ad034e26181c509f637846b3924517ee287c29f85371a5616ec504921701a6045c9564e1d8bea130426185e104e6238a6b3cd670389378627f88de9aef07bc5934d6789f614dc29f8d2b0b7935862de84c115c134fe1a38f4e9a57130c00184ff159133e697182a898af13042618b0d09fe2c4a5fbc5e90bea130c263828b0efe45e25f1c32320452f869108ba6972b038403e8f9e89d3151c29b84e88e63131c262873096234e5c2664b0b8a6e17843294b0996c20fdc5f24ae78a6e17840a5865a95471304261851512db2a8c4b641c58982130c28a81c495cb1304261806900ce146254fc57923fd299e0018ace838b) (ReplayFast.packedGroup 6 0x10c49c8316868301cc26084c3006e23142658b20862f02d417f8b1d05fe02d40578b1724620e7c0ae8b3085ff02f417f86550d3e02ac5108c1085ff0bfc1a0853f0a8e0ecc24e803305fe131c32a84c1264602bc59f83410e1601145a4807313c62d4c26580ab0bea17845a683c7062e2d040e38071022e0ec459b4317862e01ca385c0af169202bc32a89e316a602bc03986550e162d0418bc31709c61c4c369917c8e172fdc5f1434180e619544f180af05fe2d4c26384c126462cfc265832906820e6c5a8807309822d3c24a870b04ea235459d8b4d08aa0fcc559470b96a2058459c42ff873a14dc32a8aa3028a178432d8073008622042f98547073e119413a803300fa3e7c06a83a113c6131c2609323015e17a4261843f16c61c2c17f8b5916da2d745af8b650996138c2078ada8e172e1c0b08c4885ff013c03984c107f203e435686b30e1e1c2c5c08ab3158211cc17f4b8180e60bb45c4831711a12d8e5c5816116c52a8e32a807d073e2a8c055815d17362dfe10f80a8954719540558aa293c70d3c4f14aa38152087c60b46558176195455180bd17d22dfc0b0839f17e52dfe5bc8275073e2e5c0ae8bf296c72d4c1cf8c54833b0cb47f2407380e64c840ce4b07818a2c1a5abd2c30d312d5606c927a964f16641264b25880a10349458b8284cf0fd43d4925701aa099c5d248c78982130c2828501118d067603984c1098a4a6c0398d3f03392a8e05d80b51649293e206827a93bb43ec166496d808200fc5ea494f92da30ba48ac493005d1cde4928684833b2a8c0b98737033a12e239bca4f00e51a7e05e92428517151c29f83ac833b2a8c03980390a6e010c39b8f4f00d201b4145891506c6067449c80a90d3e05cc259848f022627743178c3517d62da461680bd0b3e00b4487469f978631146268ba5186630ec5b78041017a00b41fa869e833b010c03980390a6e24541b18f9f01aa17d42f084c709823d3c037819d04ee253c39b8bc30be603cc0a28c9316aa2c9c6228c4d16de2d1c92a4b55954614fc29b85bf043e2fea145c07300863d3c0378039154605cc2a384c10a6e13141858391029a2d540e2891905162fec25989190bd217d4146866d05990a2e2f485f50986131c0de81bf04520a2a5a3cc45249230ca572c2d917d12a8e0398aa3168e2b925aac5f50982131c2f082731e9e01bc0ce4b478a7e151c2608f4f05fa0d1c25383a895bb48a428084ff15b92c9e261923d09fe14144e34ae580e61304262929b15c92c465838bb095cb2efc990862f17712a8e039932100e63c1490c44338a7e130429b84c30a2a10cc2e04a9f8ac20acc8274a4f8a7e151c39b83ac949305a4512c4a51661278e26084c30b6e405a4b6cc41081a2e1a48ac4c1098a0c2a44bc55d0c063aaa3bfcc5d149e30f239bc4c105f91c8e2538c3c8d57180c2ae8b108b4f225c2d3840908162e022d3cc2d081e2e12177c119223d09d602280e904cd024e2578c5080e709d45b18093173a01cc09d8bb280e70bbc612807302c62d1a177c093173a01cc5a385a70942108c5d9815f16fd024e2d3809300e62d1c0b48c248127127c614407380e62dfc021827516c62f4439b40738efe307c021827516c6169c611803501c23e7c039807d164e0bbc05c80930d561c8c9408c1d105b0d0c46a477f8b4e12a46144737973a20b40ac8bb28b4f20b45d98737173a169c0ae815b184a0e7c5a347378b4e20b45d9827516c60efc5a38163184a128c61445a7984220b45d98c2304ea2d8c60f8339017a169c5ce83bf02822d1c59382ef254a4ad22d3c82d1766169c13a8b63006a1dfa2d3c123105a12e4259847f1766307c05e8c210672308c13a8b63164e054c17780770126169c35386ab16fe303436387370e46045c07089192516043c140866d078209a42028b93005e4b7c5248448905b308c13a8b630a8e17cc2a485f50a6e051c09d814908d60e4c5ce8bfd105a0aa454f82ef106230a42538c2508aa0ac45164831951e04b451a477f8b4e056c5bf8b47008a2e52388c5e90be60114024843a8b73010c87245a784ea2d8c0ac815f173a2d1c1dfc04317a10ca626184c50b4d09d613a83bf16fe035c07b896d01ae00f460f802d0986131435686b30d723f94194832d183a0c9c2028106877f09d460f802d008a16e41df86b30e221dfc5a3803b0d321a940ff80f7173a03544188267898e1314019826690632c9c4f192b48eff0efc35980450efe2f1c01b893903fe2e723bfc3bf0d661dfc5f2804503fe2e7449c80331aed1dfe02281ff01ee2e7406a893900be4be44ee810e8e2302fc05e8be515462eca1dfc27512da0efa1d0c1c704360e821dfc02d04ea307c2dc8fe50e220efc01d8b47007e2f4c11d832317c916e61948339065a2b946104275953e2ecc41885b904ea2d1a2dccc29144a3032179c21f048d09d654f8bb304ea056c5ce42758efe2c9c13a8bc70b720bca13ac4c1098e06842fa80f50bc209d42dcc5b916a91dfe2dc813d176516e626184c705b230a46068be50b721dfc5e989150402091a5aac13f17652c1e10f909093c70bbc611496d983e02cc05c8b4712da2c9a48ac9e3122a287c01f8bc7246a05f483049158982130c1948c29122a2c1c5bf8c2724660cc460e839b073a30940b58b46960f13042618329160e24546134b078652)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ac38983b5079623b45ef907111be146426e88d305ee13f4761840f1b15146647688df0af2146438588f50c0a4b62389c597002a0ea45ef83268def08bc03886f708fe07e443984870e26217237bc03300721bda234c48706ce11fc234829b024620dc399889f0caa1f82399c47521311c4e24a8316876311fc0fc822f00e20c5c1b3888f090e3f6443c4317845e01c423f81f925064a141d883170e261214447848508fe07e447a860508e21ccc8998933109d1cce23881f9024604e40ef91dd055a04fc0019109096e1e6c1e1873f08ae21ca389c22f00e24a149418c1502720ec418b8035007211fc0fc8485109e223c0968dc31a3a0fe46e2470b8c124e7218bc47f03f222fc2438893062e1f9432ac2bd0b4d0c5e0fc88bf1f8a22b42bf8617116e17f432a8317107119560ef91dd055a159475543b1845e01c41d887e50b73095c10945a7801a095c89243b1876208bc038848508fe07e424188a30c4e223c0fc82c1109e1ff4017800d04ae448489282ad0b710ec6160822f00e211fc0fc85e30bee0ec42d3884f111e1ff489282ad0b724edc36f88728b731f0447a45a7845e01c424283b18bee084c3f2422f88fe07e40228043009210841d882e91e760d9c1ae853b045e230c43b82c110a6120c09688a70c4e10fc43683cb217246e447888911eee235a117c0470086153c2a1822e876301242108043008a11fc2cb8f3b06ce0d7497b90630a7608c41d88627087e42e423f886d0092010c1748485079646e445991b311510ec6243848511290e3e19f938e868302640a743178aca39e20d0c6211fb905562af91ce81570bfc03985f30bea130426385e1062e02ac5b98147027a2e1c5ac80f307f2169c59c80b102aa2de45c5932316ea3d1426589a682ab02ac05980b11706278c5bc40ab862e0bfc0558341028e05540d08bb701662cf45108bb083430bfc18b8341028e05540a08b9106da131c260932300e60bb40a389e312d2130c1d085a7073a2f0407e89c082ab0c5c1a082ff028e053426084c7175a02c459e85a701fa06840aa8ba686830c5c17f804f00e60d0409e814516b62eec06b83f901f21ab4387838f175a02c405f8b3d176e0e741cf8bb5251a2ef21c7c2ff00e60bb42fa84c1098e178499183b104f216e459e4341862e0bfc2f985f501e6169c38585f30bea03cc1a08317071e02cc2558732871f17d42a4814b0552169c26084c7166e0e3c9918b43095648da1c7c0730b4e2d3c1fc814b168a2b9c2fa85e11e8a22021a0c31700e615242fa84c1098e17841a0932307621954389814b15ce3d14154838f169a2cdc5a283f71103261c15989ac871f17d418b83410762195438985e1098e13049918f4500e602cc39989e3071e31145b48bcb1882132c90d473382ca2e7a1c7c4c709824c8c039921d0652278c1c78b6b16ba48ac5b783f3257d0e3e03982ed09820fdc1c78c331712269a1c7c0d7071d1c4e17f870b86da2e4232ac4c709824c8c03982ed0bc20bfc2fa813d028a2ee45ad8b3d04f20fdc2dcc0b3134e2edc4f1896887630c5c17f80ab0be617d42d380f3027a2c421a0c2ff06822eb45dc8b5b016202fc06b8b3d176e0e745da838f881a0e3a1a0c3170be617d409e80f30b4e0d042dc8b4d081a0ec22dcc405016602c45f48beb065210345f343b196862d241d892368683013c1a080b1166e035c1c78b4c8b4f00cc26384c50b710e3e027807307ee1ea21a0c07305da2fac5b089090633035c3d44317862e02dc05680b905fe01cc17685470a6e130c18c838f068212ac194849d16e62cf45d68bb517762ef44f183a1081e0df45e0839315010d0605c82ff06810e3e1a085e90be612ac24e8b3d073a10fa1a0cbb7095a30f218cc5e90be63ffc18b80b7015a0bfc0398341071e1c2c389831916e612942d38655170d1c4e03984c317722d345f584a513c60e842d38c4122aa0df4540470b80e60bb434fc5470a6e0e4a18cc0b7015a0bfc02780730982130c34f8b3d175a2ed44f183a105be10345e0831915022b6c38782f70e66112234fc073094a12bc2d3865518a10e3e1a08317017201cc17685470a6e0e3c5c18c2b186a103461a8073186e19561be83f314dd0d0618b80ad017201cc26184c506524a645c18b4b186a30ec1d38c390816059c5cf83bf16ce0fdc555431785fe2c7c18b8b290caa2cac0598341162d195625583b086830c5c594834105fe2c7c32a84ad1669195603982ed16622c6c2f485f309861314596843908164a645998167163a0efc5b88aaa86830bfc58f84a506810ec690e832886830e9c59580b3162d0c5e58d85e90be60c3c18b834108fe10fc23f8b1905fe2c7c03985e90a7e151c2f983b1095a19cc2328b2f005e0fe434a43b1881e01cc16f804f05da2dc45968449253e1cca1a0c31700e60b7c58d82ff163e0bb45988341165612845978b71165a0ddc20684ee86832cc41a0839f162d0d0659882ff163e02cc2528b2a862f2c6c17f8b1f062e103c206834116610c5e03982df16360c5c59580b3162e0efc58e83b102ce2cc21d8c2ff163e01cc59792e706831284596431785fe2c7c18b8b170276292458e431785fe2c7c58d83bf163a059c51242ff816a02bc17f9231162e0c5c58d839f02c22cc218bc0b505fe195491889e3166602bc58b83a116460e7459484e30682) (ReplayFast.packedGroup 6 0x18647bf41a383ba068a414c53d212d208e2ff9168903b3d3c7ab41958c46065240cc00d1e3920560068f44902317fc8db480d8ad24382404c55b23bd054631b8150900725f473547fd8a8e4b6a1eac3d523091fde018908e8fe348fc03947eb80220d440e790208fd3035c07b419d817a06723f2ce071d7e058c68147e185723f9a3eac7d5029d1f7e6ce81651a251f760ad8cc48fb705646ce47d98c461b523ebc2bb0e711f5602a801701311f4e29a853b07591f3e1fc80d71f311f2e2ee85e308751f0e63d8e1506f2382a3e0c56f07051ee615c87388f6f31ac1bd8d868f2b0f0c84282e924de462a389c76523a23eba385cfdf1caa073c1e2858906ba0ea474a834509cd1b467ef8e55039e0f142b6835d1b2e0e2c06582ed00e63cfc1224277801a09da32ac02b16ad16e626583f7134d16de16f83f9251d16ae08f93248427004479e85b70a2d078605a9290811f156c368406385b2381a030c13f023203a408782ef242202147f38495027100d60f080a7011d00ce302847120aa20fa008c035002201843dc401180c60044019821304ae200a019c1d300660ad42b2926d00221e6c79c8293049e084a031c88f002100ce01985aa80c316e400840538d020682008c0110ffa124c03080531f45018600880030fb9014e00887fd0c421f5a01cc1690dc500de7318c9503e638b2019c011006619fc4274033806a4e243db93890e161fa401a903d27121c2c03080630bfe08cc019851f11463a3a019d38900221ff47ce87e52362393c2ee87dd0fb611bc3ef40158b120f2c24591ea802300dc00880330071004600a9345006e1c2c00887e10caa1fa201cc0530fe100de008805311ce005411b86110022014c47380150b064d1482b88cd0fee1ec40068755006e00e43ea84dd0aa64d1a2d3c37b1ce5014e00885ab006a40f49bb4033857a4ce200ac7952672004401a87cf057a1e52008c0110027155c2bd85fd0c223c9a008c5a700661f74389836f0066004444780350f8621fc54f88348023014c0098011002a1f4a389c0330b4e393c42b45a7910e00ce38980350b4e1ee430890570f5a1a3c40c91d51e86202401988148b4f169c2dc87950fb2184430280530026004400a8583213a15742b18e4f10c61f4c3ed45a784be084c2d38795806a1eda389c0350f96169e867879b1e1644c2136c26d0ec9168e23886050ac641543b2422f8af6168a02fc57b1f49017601e939a806b00d44068713006b1f04030805f00ba018c01a822f0c2243cc2d340358fd600d43e087951006476c3d1879b1e1620444048e4f09a6208a408c75f1ca2037c7e9881109f6444440e4033806600e41b0924c8b4f00d42b285fd0c8e0ab47f385a711511fae3e080350bfa017c02e806100c642ac3cd8f0b0fd608bc89547eb8fd6206601b80391032208c2b491970fad1fae3e080350bfa42ac3cd857b0b9e200c3cac88f0fad00d601a85ab905216e43fb4035806a16ac3ed85b9101116ae2b980330072217201ac5ab0f2a00d401b87d7057a09c23cac7950caa1f723cac70b0f2a19543f287e900c2017c02e8063045e1d943a2875f0c020bdc2af8fd3099a13ec1c387ea8f2b1954030805f00ba018c117848b0e161e5441c80391daa0bdc3f44839806600e441c83f919463b3c1bd88731db120e601a8033007235041be8c688f2b00d401c87948b57017c02e803500720184031888b105208bc2d58443113e123c3cac79507e60fd46a04795806a00e46a483f71da916ae030805f00ba018c414822f11160dbc3e080530026004400a8795116e1d942d58693119a1ecc96f88e70fa61fda3cac8ad00c2017c02e8063105208bc01c883906fa0dec4598ed30f2a3b62459c8731d9e128c76348738952127c7644839915a018402f805d00c620a41178873111607cc459844f1072123c10585471d420c5c15f48b3806a00cc01c8ef11d9a352c2518ee6915b018402f805d00c620a4117888b006a00cc01c88ad0886227c2478c6907ee328a456c06100be01740318829045e222c3008033007222b46508ca31dee113c24488b6915b018402f805d00c620a4117888b006a00cc456846f07f222dc6338c690912113a456c05f0066018c6568795195521ce414888b115a018402f805d00c608bc01b803910e600d401b88b306fa34a41fb8e40916700d401b80391c72349a456c035006600dc01c8c6319060fe464248a98c8e1f6615987d891471fa428287f0912700f47b3488f84b2084a440c25f269521e62b484de90e721cc71d8e4306f2127471f4873806e00e41be837b1c7a127471b485d86ba0e4a429c16902ca35aa417cce702ce32e23e0c05f00ba018403187c1105e08bc429885d10f2095c15e88f5001a223c017805d006a00e4030888108ea11c443988bf06c2393c41c88ed049a08ec9dd488180be00d401c806318a63bec6a58419089d21e63e087fc90bb1f0441785a70ff9214e3e0884f8006223a41cc05f00c63f6422747c18f8220e43c3880c90731e1c02f80632102113c01a80391022110c41bced31a8e0fe46a547c180061f023f0c8190e1620a23e0c80d0e2716e43ee46f78bfe2e3a28cc46f08d3181c83d43b1952e13da18bc627001a095c12a422f862e0d9c7ec86f7062e4a14117807107620444234847f03f2228c1b3863f006e00e423285e30bee)) (q (ReplayFast.packedGroup 6 0x93425684930b2618f47e580890db248e417140899bc62eca00fcfcb0b26482c5fe80a90cd2008400f808903761e0495c83a88103164c31e83af0a76151c0404bfd8cf617a431e8fcb055614f462d481d97fa3792171c39523360d741a4881d05c60ea2629c573072109e613c8c531991319600682be97672ecc4174c6380fe026262ec5370a8e0e2a079c5f50be603ca4fcc50113f1316646f8272978731d41698c7280bb2f0c5c8805d07f238346f3859f1c11315e1a490c298a7058468a4c2980de30a2611c25b04ed259e4b38c22988701a4032844e98630d4428e8c2980d6113a613c0032481086610c81da97ff2d846ab41db83b644d42274bf587d200925f9cbf517fe167c5f9816102b236e210cc219043e32641b24b9197223852612c4c50a8e2f225aec1cf16b9308e98682c89843107c1454c1f850206fa004ce2518fa385c71080091c212a4e2828501152508ae8ca859503f208aa60ece6d05b2380a60dd285250604e2116c5950459305e45983ac938316649d18505138130466fe82d91ccd2c16280850516092fee00f8bfa801335b41bd8008980f00b4018802b18c902ee05d8c06981b0b647374bc9864e2102207c8b3075100262078008817702ec5e44c07979202fc05b8c78804b00840124bff97fe05640ae8d9e97ff356c0b08dd886cb0ba41a1836497fb38142cf8dfc97f7008c09c40f381e622b25fbc1f924712fd65fa815902ba364a5c8cdef0b3e388202ec05d178508960b18cb680bb08945c8805c86cb164c1d782e906ca0c9a5facdd102c235525f3c03d17cd2ece16c8bb297872f0c6904bf39aa205746bc4be982b205846e34bc39a3e167c6914b91876a2e442cf8bc280bb089402e8d6497cf010401f8d7097cb447c6dd4be39bea33dc0af8d7a97bb37d40ac8d7a97af340c703815f1b092f5616a8c8896bb010c5ae4bd39bea0b547314bd19ea64bcc1644bcf979e3bbc1988edc979f0cec1968ee497932f2405a80bd191d2f2663980b91bd52f1e22a8476978b36bc67581651add2f0e6f58df31abe0cec02e4bc182be058467a4bbd9a12057c6ca4bb390a62d925d8c1cb04ed2ebe66d8d5f02d637c25d3c17702f201c2165c5570bfa0b2a5d2c1671d190206040814e8a7314e42a58390973b412c301915e973708c4169906882f705ec0d44b9782be35520c3c047030d2e5605d80bf1c2d2e4e06b8106949f00f4527427982c6057c6cf418791aa00a40c38278821f218c0874b919a4601746b64b1b8ada4ed2451c37724c501d603a8b1a851f0a3c04c418984be0622429c82f10a605640ae8cc6905f228c429882e914733346a7816b1b5916762ce88a3195e0ddc65248a386f20dec76b459d9d9632a41be8eea806f00dc2ce88a2971f124c9434591856607542b2859105252e26096873f1e7242fc7874b81801a130c31291c296ff15943244b7986ee0ccc05c83bb0e3e1c7438486a51eaa49fa5bac01d01512dc68d4920296db0034869485382b6214a5b2cccf1b4a057c6a84b6389021d925b0c1031b5605640af8cd496bf38241be8c7896bb03140384b5986ba163c1d64b57808e07240384b51883a0a321c7c38f230e0c321e3c3cd078e01c21d9c53b0a6a010c02483b28c0f181c4e24b4b8c0e133a5a2cdbb1ba6167c6ee4b439ab2057c66b4b41801a096415c92ce967f121c33148858b12062a3b8c77111092cf633f93888d471a0c88344078c2a3e0c3a986a309ca101c3184b3b8bfe1d2c2678b39831e09ca59bc6570cb2179489e48498af6075411d82af0b9e1b5c8bb877710912cc624588f09653073413b4b238afe15ec8714b218c4e18947bd4b1f8ab21d54424875c963b02e4948409f86ae15ec7db809f0f612c6e9498379232524d611d823312692c66023818711e12c5e242845a9623095c1394adb839609ca36bc1d50af608ec36b935c957b3e4c17e8794954714d43394a9f9d8248e46cb460b86ae182c2399200952f159437149e3a73217341f848ef81ea0c7a0d8c0ff04ed02060408098821b06c42878fd48023444447781c9036e0c94312858f0daa278c21a9373021a046c459801107651ba63d1879b0f4e3dac79c86e894933dec1d6461b8c6e4cea1ebc3d70c35227e15b889e91974de497d40118022232a49cc0111271289600892e2838b00440e2473180221cc235ac0110d69278e0088f068f7f00443df497d802237e238ac0110e2925a60088fbc926700447d44189802206223cec0110f3924260088db687a700441e948f580223d02478c011267923b600890d091cf004480f48df80224b9246ac01125dd13b600884ec91a7004479e48cd802247ba462c01121dd22fe0089066916f004481048b380223eea456c0111f3d00a6008802880e3004403845a7915a169c73f83791ced169e1be85a6915b32446478377191922ae1bc8c6e915308cc49748a3993607bc719489f80220714439488f957a0fc20cec041033907ae29281ea90531534414488b8c823fd2377c4c70ddd221e30091889103181c62c43758abe0dd2296c5fd0a5900d61b4803490ff0ad445545df818a2dfa1f0c2c111010d661f08358893312642ef4773801a1dca439c00d2151218e00691b490bb00348e24273801a09ca13cc00d04f1183e006860e90af00348df420d8bfe0832427c5971bd120e62b693b0906b) (ReplayFast.packedGroup 6 0x34e47564b9b9de636742068ee0972f00348e14b958bfa44525bac4ff13392d962bd92d508c12d863ce8aac96bf040445f4b458c0a0fc25a1c2af14852cae2bf845f8aca117a24bc1dd092d0b4e1698de4954714ec2a185c0927316241e289391ca9106e9dc841a949301cc1be8377165510ce29f8537086616ea38dcd9b0e363752147c0cd051d0d361a8834d0b850cde0398337065630ca4fcc57f1cf124e611183ac84bb010c02482e8836f06dc014425b91660eba121c241048601c20f3c25b04ba079c4b4479f8f3e3aec3d685292019244e54582f715dd24462b6907491eb2e2c0b08c548bf717ec6e348df85d2109c07b455186f6327a10ac215044215423e1ccbd0f86366c0af8d1090a705a466f484186664682417c8b320710896429882f16860584112423f86ba210207bc0f7047e4f32447c57b111d1bde30986f684df09bc66e419580220652429c12310a521262ae8b9c819f033c8f3479d8ab221222dbc32b0b6d137661084dc8e03124c380407b8b1201ea32ac043127108262be82088c130adc3ce42f18c120bc205ac0b50ca9207631f88f48ffb344c711815b1bad1f7e0c684fd14bd1f0e0b0816319891eae174841b075e012446f459f86924b1a031c0631ce1106e174841b09bb151c29f83ae879b0f347748cad06f23b5226bcf8b1f2a08ba18ac3150f850f361e68ca306ee329a1e6c37b06fa3b2218ac31516bd0e2699782d086d3096c139408996b20222113c37706f63272044c35d231629241ca40098b32002424990b30112047c9458fa3250e164c2ee8c4318624c24227827f06ca0d243c090850a760da41b380a918be087c11484d726c2194c09d8147044e2d12179c18f011d09e613c8daf1ade059c713422d845a388a13cc7df02b205746d0422d98fe0df4707422b8cae19642ee8aa2844f08ac2ce883104f208b411342799dfe059c6d1422da482167c238874f1515089e6ca81671dd90226004849309ba089c0048493217a022411680cb044e002424990b30b2612dc1a6916b0f56026211fc16302c2332a116c23f078602248b58493001202241138a09045a002424982270ff908fe0048493044e12da116c14519ca03da113c2270242124c13f8794844f02242498009095642cc8b583648423051428f41db816602fc67b408983b6002424990bd011106f613c8ce881ef35bc713816b19d502260448009092642cc2cc928701ee30a49b240f785e60d92044c1db042216641c481db0012124c8598fa3250e17ac31093d7079a06f41ce8c3102ae053c0429091053a08a45fa81390ea203546038be70112244c747408993f22444113823f0d321abc07b8088837b124c0048fa30bd64f5c310928703b642cc6148157029e0a745fa8bfb05924f6c0de92f7045913768c88ff2871300240ed8219892612da108d277029d076e0048493216616642558c310422076c10c907e84230484621844f069209fc2cc8009092642cc6188c29095618f41088389250e164c1b281a10f023fcc29d836906ce316c62f822917ce137406a80d701b204e46ae44dd84560e2440e84dd044e0fe42cf8eda89bb13741c48bcf24f602de05b80b91d0128265d78bc124e635e2488c33706623b1240ec59d1a8a3bac76e92611d951ff641788530fbf35740b08dda8fbb410c8a5431586f60ddc63b41bf862a37ea0dec1bf0f0e06f23edc0af016a31823bfcbbd1c311d3e3a78e8e86db0db4504474f9c8e138c73e4667a7124a840804095812a199c0ad8b968ccf334c0ac8cc08aeb1f7c6eb451f97362f4a1dcc3b91c0d137664a8cb30b3e32a21dcc3b91b910e261c48d3288fb02f495783770e9e11f21c4cd4d0b3e3512171c15b1a0508ae7758e8b0b3e3bf2113ce8b1a660fe473d41bb978a06ec66c815f1ab908462cc84c3098224443bf41bb82b6056466540bb96ca02ec0ad8159197502ee66d81651abd02566b28ce102ca36a2044c2d91a4902065ee8dba80bb1f6c6eb401f97fe2d843ee8daa801312a4621805d023e164c00480e30286124c13f82e90752021484883671f8e04e2004cc430cfe0174945811f0b2619742cc8493185209fc22784ad049a421417483a90cce0d441a4916b003e14ec0a982bf04d2465c6138bf3001101762548c430cfe020424985930c7a16643cb8c29095a093402e8bf5012a021484880bb0cd208a411381bb117e319404441bb86ba42143c093db257208447ac4089812a02148488bf50c7a22fc15f88d504ee022448488f5032e15d2044c59327a61ff40788781011102ee0fc8bf50b26465464393db02720ea4011854f037e4dba04ac5930c7a062c1d7918d06ca14ec2a3861d117e319467f405d9886166424980811852093425692770b2618f432e920b012a424487f82c51f8e077c9b7822b0bba187461881bf028a009c17180bb0ea2137402e8c27181902562498c43010212b41b291950c3a43fc14e9091231a22fa044c63d0bf23d2461240818952310c2498081023604447f981f916ea35f2040cc430926164c31e8599095a30a4126808106a230c4273851f232a022436c82e30ae2213c91c40818376310c2cc8c29049a1e5c25684930b2618f432e808106ba1b64171809524722fdc0798bf3103a33c45e882290ae20e2464c8c27172a0172040c4ad1bc6310c2568493010106ee62185991852))) (q (q (ReplayFast.packedGroup 6 0x14dc29f85bf18b217a42f9828b022e24641218a1f113e23849458405059e0134609428b85fe31642f485f308762c2455584ef05162e140ac8ba085af0ddc1e0428b969201cc0189035164a30aa002cc5900e61304261923b16f600145dc8bb5176e0fcc16f83770dda0be2002cb7b09f601cc62c82d707e60a2c9458405000a1d9a16bc2d917d50a2e62c802f051601cc1768c5d0982130c16b428ba43e2dec3b38b7b00e600bc01884e9121e2c9203ec07305da317403a84c109862eb403e828b177e2edc1bb9224851701f429b853f01fa16fc03a84b30caa0a2a1b6c37718690a2e5d680730bd217cc21d828b186a2da46168b8506ee1f3a145c73108fe01cc1768c5d09820db41458b07181e13945be436d9bc60db203ecc5900ea03f42cc8ca300e61304261923b16f601f45da8b5b176e16dc1bb86ed8dda1c741e0407d994601d407e84b30d02195403e42d7986a2fac1bb82d714f220f6539889714e91d9e039803104f5195629f84c70ece03a432a8c168ecf01cc1768c5d029e45ac145407d89f62eb403982ed18ba1cc423f802f0bd217cc260843b0c2201f40918a250516198c04d93d30f66035435f817109d2139461a8b6906ee4982272c40d09c913a603982ed18ba130c61580f39f420ddc53a407d829e03cc03e836c80eb03f41e58bbb00e60bb462e84b300ea152403684e9194a2e1c2f7c0e1259513a65dd84e9074e2d3c0af8b8701d24b2a2a4c5e90bea17bc26185e1091e41c203acbbb00e60bfc65180fd00620bb429f8537185e01d42a481170ece31342df83530486287c4708bcd277a2f623b3c4c1098648ec5f74549970e05645d184ef877e0a2a272c15914de2aa45578e4d154d01d60398c2f05be30dc1768c5d18820cd45b583f709ca13a432a8275169e01d459744e997762e8c6f1815b169d1396620807307ee0cd45c3894f063103f665180730a8e17cc26084c30a2a245427284a308ca03f4194839d080a0f0c3f88bbf188a0bfc19a83f311a103f665184e509462454277807305da151c2608537098a1d9c4ec84e90282053445680fd0a911d9e2a385f308ca130c260851500e61fc462283f3194d139648a84c30982145403982ed18ba20f41878a890fe22efc6228c3b07e60ddc53c8a7314ea29dc2fe855d0c2615e427287671f061a3c3bd864705ae1c12544c5f31e4920f603982ed18ba245426184c10a2a1cc458487f18982130c41e8a3f0fe211d42388a88961301cc1769233177e311461d8c3305fe0fcc1bb82df05f21bb438e8c8895bb312426184c10a2a313462085e90be610d4617840915b9245665184c3098214546268737147d13be26184c10a2a328c0398c9f16122eb451f8c45122a128c62a8bdb1866329c16f840906de13ba5edc39d17b5329e62a85470be6119462285e9086a30cc2048a6f154e11cc55749158986130428a8c9f175a28fc03982ed18ba12cc61d837714f229dc2228914994b05640af8ba3077e2d3a651c4b90796311a64fc4c3098214540398c41189a2dac1fb8a3e988f01cc6288c47193d23660218049051523263888c970092011426084c3113a232446c84ff168d328600e8d2e96132c2451f8bbe98130c7c6044c9fa5a628fe26084c3248228fa5edc16316a528fe26084c3147d23460398031188a2d4c01d827a809b01cc01882ed04f600fc02688d117b530f61bb8c3c8b7301cc2fa84c1098e4c8c0a38815179a16e45b54c4787e6311a527c3f3149d2eb65d68072981332746044c0580e60cac1998c2a8d3f053434f4b4996920e844b64bad87e60fe45b44b7b85fe2edc05f8bac913301cc260885f10f60bdc44c45498a9217d41548919193a2e645bd81671809327615a916c800b01cc0208005185e30ac9738c2c9693010401d8b4898b301cc199833518692c2603982ed16112dde01f803d16ed232e2cb88ca9787011c8e08c5897832f045e14c9989c6226a64bc05b00b2139a649d1d91925308e1d28589073e088c2e041c3a382308c0e14817902e194a649c5c32332170217dc33305f60f02648c57321e1323e2c488a50b8132261dd8339191132366f6862f1be53226199833b1da1321600189ae92bb1404282895c8a1308ec2844c839fd63c3482b4b6587be2d923a0c3df0e8131f60018aba98f7415c7b48f7c98f3074c30d4c778246182a207c003128d0c861e3840e836f189447d8083064206da63ac00314f531ce62184b298df156c11a81d303f5027e04f892298d715ac341865298d3471c2d2809106aa4d02633c68312a12c1612b8276907b2c149b8438f83b220f2172c2e5071d30962868c2498cb17f4318472f8e5e1c123d2c6930f4a448a618ce9f1afe102c7534c278aca191a165c50105952d2e0c78b4a984b0c7447d4c218d1e21fa122c1df048930362fe83df0c15301e05991a097ff415c791808c97fb14ec2a185ba8a97153c15545418a82152c1d74be997d2395a1cbc39727192ef65de8e0297f72f146d34bf5805a4af23edc7db015a33aa5f9c0b124f52fa671781ef192d141e289851100e10bd628382f510912f9e2b5865897bb0d2c5ab4bd584ae0c7a5e9d08d1a612f466ff82d91cd12ef65de8bcf97d2354a5e2c1671ac50b4e1698df697830b645ea4bbd82b2360a5d9cd011b06057c70144d18aba180c2684baf861a0c2c0379258973b) (ReplayFast.packedGroup 6 0x3342079c5fb1c05034e3028fc2815712045b240938b0631ea03ec39705d101d612e882e80e719fc633405182ba2f12026c0910fb500c62be8f72805f0abc36b400b88e63e347ed85c706ae17448898458800b003430440018002001400584a109560972005c001005e0132000c00500e614fc29b8075000200c400080750e62001403985370bc2002c028807d07e62eb4596814902760df432d81c501f901f603a800500e602ac03e405189f6001403a85f50982130c2638ae7028e1fc45d68963264620544d484ff134d002e00080750e6200140398051188a0fcc0698b3306fa03cc04981490276071400540f380ea14dc1c1899681a700040398051188a0fcc19a8075000a2b9c0a38b6f0126099c1bb840518760ca42528ca680a3000403a8731000a01cc26084c30bc21454635805101a603cc0a4813b038a002c1f980fd9742300441882b108e228b2079c0010bc2130c260851518d601440698bad0125034e002807301570df452484af1669024e03a85f5098229cc53c8819132d01460008075000a1cc42f084c30982145463580730bea051c09e814b175a0714005837700a212bc6044051800a04f40a384c3098a316461a8b67173e495c2029299185610243918c38801728a453c8a71056204b45cc4001815601d4002807318820cd40008c4d001616644b180d3165e024c09d8ba300ee01441bc80b9252640941e040d38b720012005c001189a001429b85e1193e28fc0a4865b0e6e3142000c07318820cd400284c1098614540058599186e034c597837901720f0438f871d0e121a9400040d3898601cc6208335000a13140a3813d16d62e8c1fb80d90f52101494c8c2f081231242538c5080eb001403982ed18ba12bc25583d1188d00c625684ab006216ec61e8074815700142568c5081273104002807316d60fdc03e837900a3024c61b40318986130428a8005095a12ac1a88432800300049498b6b00ee04ec5d1400b812600162f485f3000a002c017849d00a100be64b8049008a01cc26085e10e22034c01883d1005e22645a3888308ea0bdc63588ce8063034c64b8049008a23244638337015601cc0188c451716293c61940d38e22325c0248047008a130c6268bd9185e253c64c40518e421e5a026c07305da317464b8049066e011405580310e2222644a7802f06ee30d46158a4f170500be0248045192e1c4444c8b47008e130c433807d08864552005c8d9000b01cc17684c10a6e130c2f080050cb62c2c635867f0a2a00bc00584a3095201340288a3f175a03cc34f80d281e728fc5d6807307e60df40a68b2c80a301cc5df8c4518aa0fcc5ed8c550a8e17cc23285e9086a1a52026c5e90be614dc64f8add065210e41c189188017001458585e118d614dc32d800b093e01340288a3f00e60bb462e80d306ee29241fc814d16cd014626184c10a2a14fc2a38bbf075220b447a404d80e60bb462e84c3098217846358515186e31340698379165e45ac26e400b80e60bb462e8005098613042f08c6b0a2a14dc32d8643001601345df8c4518760fcc1bb885908f9013603982ed18ba28fc06983f306d9002e03982ed18ba130c2608515186e313464f80d306f2053459740058016001402683cb00e60bb429b8fe9095212742a385f308ca014203ac0d325a50136002800b09523142005c00500e600c4176804d001648cc03a841f105a2a2405580f3176e2dcc1bb83bb007a4072079c07305da317426e80ab006214fc29b88f50fe216642df83a127022ddc52490db187205845c140d3898613045498a9509fe2a6a03ac5470a7e0ea4005853f0a6e001424f85bb009a01cc1768c5d0e6201463f892d280170134039800500621304261890d0a2a0d445bd859909ce07240058bb717520ccc16b803f2039002e002853f0986130428a8537121a17041a884e703921a040178b7b009a01cc1768c5d088200c4005830f105a2ddc26e916b149201441fc89f3077e034c0ac88411705014626084c314e629d42bf86f6801700141a884e7039201ac29f84c30982145429b890d0b821a04017849f0b3201344b68c050be62dec03985e9089e10fc528800b07f227cc0a68a4915ca01cc01883bc8017294403982ed18ba17a42f984c10986002c0a689191492227c53c8a7314ea28a430985fd0ac227e2005cb7b00e600c44f9805124f62d54386800b01a60be413a8a48809b00145dd804d189248bc4168161170d013624f8c50800b03f41e58075194603f4340802f00e60bb429f853718ba12cc002854900da0d142df804d051603cc5dc8bbf176e0fcc12140f380e603cc1f981168517152403685ee822f2e140af815918262d345838ba081e70c3c03982ed18ba03cc03e8a4906ee05045cf85ef02b22e0a079c07305da317426180f31875013629b853f096615241a285bf00e60bb462e8bad074e045c0268bbf176e090e1bb807c822f15241d3806d085e447c1e48ca1029d013603982ed18ba013403e837722b101f626084c3244901365c5815f16a5001603982ed18ba01d465180fd0d02166429f84c10a6e01f400285bf143e01345dc8bbf176e2f841f9837714e5013607e807d0a6e14fc65185990d0201d400285bf00e6287c17f804d07e630d46228c2d17960ddc16f84cb05f5013617f807305da328c07e85990d0201d403e800506a6)) (q (ReplayFast.packedGroup 6 0x18e09c806302e612d2031c1391d0a018c202842b086210bc73e806b1a6600b408a832f008209ec1fa8e8a822b02f40578e81073e33da035cbf90d7a10e448c406380c63a041cf81391d0a018c7408115251634cc0738cf7015e01aa08ac32f073639f2035c02d1fca1acc74583f501f5018e945819d0222045409c8e8502e60ce40bd8021004e018c073821080c702f49458d33005a0194035817301520e9c21081ad183e018a0d6ce7d008210841008e85067201ac0368e470d36243c3698599035a14743a7417b9ce204e47428339017a0674088928b1a6600b40328115008a05cc1408e47007e1a6c7f286d30d6605ec108ccf702b636ec10880bd1a6600b434e86a7192a4adc745417b9a6605ec04281ff1b7505ee0548029040205ea0cec13902e603a46dd815b19ee0e7c25c41398272108c92f8dbb01c2056c6998cf7005a0e7c1d38e811cfa067495d4399817a0e7c74041399ce2046c746816302ba33dc6dd80e91fc2447c8c1841d027248e424a82c127a504e673e84051d1a058c67b815d1b7602140b98c950a3e0a7409c84651d160e649ad8e80846b074c11a82088df304fc7e346f789fe11a2376c67d24cd1ba617f8aba8daf11d480846c787964df2352c47510f91a7e467888d11761c4c437465590ee2244461871311ad182644a88a71d7621ea2fdc045037517e606591e68beb0fd422445378872095c5a844638b26118a1d6c3ad1eb913168148493001212d210cc3cb0431120615886e907e107de2b28c27265207da235c04520b910563ee939887131e74262438185622d12179c55b04760bc636d875505e10b2e2bc82ca83c3078414982f313ca1f5c60a892d268a29ca179c00f052607843eb838104be0bca1c0c9eb08860e02179c1e10fae003c30c82931f161ec43aa805f09f62a4c3128389001a0bca1c4c2bb0c76196c29a853d0f220aa409784f1225e0cda0dbc8fb009206da179c78913350a9e1c482a685270784007829305764e52149c99f0fae2a5425d861910d225f454684810576198c3d7863507be17fc3c2824f16da2d042a98133025e215c27d84ff153606dc4f741e183c20bcc15e800f0c32105423583830f82154c2b58b3f03aa0abc54a87af0f5a3c84149824f167511ae179846b0a6e16962b5868324cd14de5318a8c88d7003c29b82f307061f0429a853b0ad6121c0078619152a198c3d787ad1e42432c091846b0bd613fc82d8a9a8a6f0bcc0068c6b14ed10560f0800f0c323e2c3d887ad0f6a1d5479087030a6e105442c84c4882b003c1ed86191f161ed438187ad1e421ebc80787b10eaa131431784148a6f003c30c843d8d963e2a179c00f087a0bcc4cf44c58af6156c157802f0476432c2d282db067602d2179c6191f161ebc3a987b10db625cc26284fb0a0214144ce899b070e1ce47c288ff055a0bca262c4f7132d10f6007868318d6265c84685dd1336121c895843d0f5e2dd4722443da2564c5c3d741e1930a00343e08c6b098a28bc1c08a32801f003c54281e1150e10f43418a830af6134c3d8875513321f047a88a7e887b26640079389150907860078a850cfe06844f3400f832628ac15885651332064c515808b150e190c007926d0f36279c1cb81f907b211fc2468b8914f9064e0458a870926164c90589e68117064c51582b1032628ac9998a7d032628ac151808b14dd064e15a86110bfa279c2b28f291d56160c54083e1125d03ae08a80eb0a6d003e515892f150a279c0078a7f0aba0ac40ec926d087a1e8c3cd8a870eaa3ce4310934315063c3c52d8a7c801f24bc4548a850bfa132451582b103b221fc2b288dd001e1e8c3cd86e303c21b6c79c86a703ee4e643638251032517ce790868f13c517be3d186db167207da2f4c3df09062e22041c625010517864cd879d13890bc6404818f05e1175e17688108b8f42bc9a945c1856a42ac11d8fc08b7316e427f850512c916e64ae895e8b6f0f0c29e90f11fd2025c17e88288a930d445fe87808a8f16241d742d785ae12142438ad48a7f3afc70381611b0914de35e831e8a4315a428385ba836b22cc37c802880eb0f9c0da807489df0adc3b944e994fa037c56844e78b1e42ec8f883250a420f9c45944c7856e131a272c4850995137624293c689971d9434987b325bd131e0068259077e23141ec8c76897f08ec25f44c59452110c51544c383b21e2c2eb861a8983473407b400180024e4a13ec00104f9125e00093ca88fb000424b443b800224e221cc001172d079e00081e6842b000410a428f80020a3a141c001050510d60008b7088670004445441f8002258218bc001062d088e000822284ab000412a4419800225a2204c001109d0f260008ff68783000497543bf800221ca077c00101dd0ef600092c4875b00048d443a1800246aa1cbc00110b90db60008f3286a7000462d40e5800203921a2c00108310cde00085f8865300340cb887885ff459c52242fb8af615fc58742f985621dc213ac0010b1214f42a7827484b7164c12d427598460eb2121c24304e90b5e57f848315d50a2e00189fe84eb2bb42418b008143184c280872f0141099e2bc850123fd090e242937a838b000c56541bd8af24b8208bc1bd0c5e045c671816302c2330a08bcd0b1c3503f61c3818c80a32ef40288bcf17f503ce07980fd10a6369a07ec15d02c6) (q (ReplayFast.packedGroup 6 0x89c02d85990a3a11fc7fd87af0ea61ec43aa9009093e4d2431585010502156c38242818092011c021823111960a0427b82e3040a1f12171c043008a33242068d0c850308dc3e3427d88fe122c247889d112a1ef47c6885e84eb09740e1822708fe3fec125cc210f59089e12e84930391084623f848b091e1ef44618227114d070e12e82110d02070c0e44227a0b221da0e1c6810d06129c24f8049008e089c0e193570b0a142c27d85b50fb211fc02480470036010c022805b09161ef49c688cb060e0d54168869f18222f4440186091b020fcc1bb885a844f236c245848f0f7a17f4458889b2092219a108c25d0092011c108858d044e163c98a8832844f097411380490086092c47587d307061fd2125c04900862d6423f92df0f621d540248047091e163c27a84fb04960784437424b8ab208ec11742278b1a3f22108c0490086124c3e982111f92236a108c3830fd908062e7877700bd07be238887a83b7012402283e323ca10fc313880a8393000c44841c38092011c0d6c585262906560a9935902ad030633f90b28023188c2c78fb1092a444400886d503920d44842844d035a0f1c0388db3208e0ea444480a50182030c06281951546107416881db03862f0c0a1805083b70b4440182d1183a30441138c75090a25e20d6c01122220d447d881c90c46163c36a9085089a443c1e3807107520ba4444853b014a06548e085e309bd00468888fb10392188c2c786d5228200441f3844d0641042e8888fb1039211ac08583c709cd067e123936b00450676119894c819b033404c4199a1ae261a0bec2370562155c31c857d03b205f432385c90b9a10549cc809b0dea1d543ae885106aa3e6a0bec1d90afa18e43d1879b1ed61d5479c92d710a2211404d83b5175505ee104818c827313ec3b1411d8c762c6c1e083c50e160bf413a411387ba0d5c7b841078ed611cc3d240e98926275a070c57b0ab608ec0ea85cf055e00bc3bb8c6881bb381c1718dc881a3074c17940c9875a10a47f940b78af60e247d2408186ae02aa03bc0e9143901ae2cc93d4809b01146658081009a01ac65a404d816e318401580491a0e015c00d8059019233ac02680d106620cac1968d191a0a34248bf929b19da13241ea807681a302040228ccb1126037416a8cd9028633f2064cc610102011466580e7027633640b380dd1a2e041c35c84a5094234246878339233902de0a3814d19d60b5467e4081808a332c0248d07081a343c202879680ef011c677817d00aa016492786c30d9a06a40f782010496008a035c6bb172500fe08f928b0d7a038448c8b8d083a10e2011c06b007e3a1425584a100ee35ec0118427010236ec03082e8810301dc6bd803f1d0a008c2138e7d083a112c214840509423a342558e811d162fe47388169235a33dc19b80c3001a246469988a31cf64d6c64a926f24e24b1a011c03f1d0a128474680771af6046c745804517f20bbc6dd84552406044c01180ed11e239c413e800d0342018e4d88487137d00fe03b8d7b007e34cc945803f1a6601ac220811d080a018c05b8449066a020205bc13b023a3a2c6dd8e8d08aa1cd43838477028e32541be808080c701dc6bd803f1a6601ac09d8dbb08823a2c94584a5080a04747408339028e112464a873506f602dc961403f9d160fd407d806b00c632543178e8f0d661b2403b8d7b023203240688139069e239c5ab81cd1c8e38b401f924f2496132473d8385262504e606880771af63a2c35b873d0d6600b42208e8109620ce42fa840505de36ec09c80e71fc904e61d38e7d00822fd2068c063192a032403b8d7b02323a2c1fa86b70e7a18bc74786fb0d5a1b3407a8441009e17d420282ef1b76034474084b103b60e9c91c8e7d2406044c0a582011146008c5ea8e7b033e2f7471692b11c8d034674584a51d1a2f1c1b7916b02d233da031ce8b07ea1adc31786fb0d661b2409c8e8f069e3a2c04880771af6018c6fa8119094a0344473817b16ae3a340e68dbb1c8e11547168bc708f2493c1be81f3109105ee1a788e7039a04fc01b41398d6e1cf435986a908823a2c03b8d7b1d0212e419c837b023217d458e840517c901de035813902f63a2c0ce8e85033234cc74083391b76051c64a80b700ee0dec95341999d1605ec6dd81ad07ea066474241ad82f636ec06e81391d02067474284b106721ea42068e7d074e059467b419d82f636ec0ccc4a1174905ee0bd813b1a6505ee74581391d02066467b819d01ae05ea0ccc19d02723a0409e8c95027602dc69980d7033239f41968e8b06f60eec20180f8833304f41d181991cf60cfc09c838d252906760cc8e7b027204ec6998e8b07ea3a142508349033a04f49088597258e0d741c68794833b04ec6998e8b07ea3a142508e8d02d633da0ccc13b1a6604e4740813d192a2de4745417b82f644dc95b417b827a325209cc4a51d1a04e40b5839d19ed04e62528e8d09563a147458e7d065e04e46998167027636ea09cc40b07ea0c6208ece8b1d0a0fcc040ce7b17f2018c6fa811d010235ec07086bd171a246421c814908560f94258834711ce04561848199162102060318df5027636ec0b3848f1d1901ae6fa806380c635ec0b08e8d02e62f8c04081150a3e050c699839f1d0201ac1cc803d1fca1acc3f44115805a00ac6998141192901ae19683a71cf9) (ReplayFast.packedGroup 6 0x27920fbc2b303aa07da195cfcd00a70cc455d833f156e0c8455c832b14760d4c029893c86a717f4240433f867e2aec198c3211572159401c82ad065628ec2fe8b7f0c8e24f43cd8f0b06610cfe190833f15710c8601c82bd134900e601c8ab906422aec1a98ab70cfa2f9a1a9c039157208ec1958a3b055e1ce4559882313ea063c58889a4864300e455c832b14760c8455b879d010229c2190c039157215ac32d800d134900e61958a3b007227d419f8abb16fe117c49e857f156a3f141904039956e155c1958a3b056208ec2368abb00a624f4123834f0046395c370866d071e00e472f405380a62a9c4fa849103f10d3e15885f2866327d48958fb3156a3f1434a432b934a27d41a78331065619fc88d432b95760d3c195893d0d461ee455b934515650d3e55c8565065624f40e9833104660ad443f89f504be17bc4d2433f987e014c553432b86560cc615b89a486573f9c4fa405380a60c6455d405393ea014c3218ab7067e0cac222833115750cfe202833f06422aea19fc93d0bfa2adc240898914750cc63c385330d090cae27d8501070e2ad2190caa70633092c9a94307864a123c008810b086d0c162fe8f288023123c00842f3848e008a008c3250021031e2a2853d018e0d4a00bc017098d06d600b81b485c7005c290425b802e096a140c017182d09f600b850683cf005c0f34275802e2e9a109c0171661084600b87ea8407005c10941ef802e24220edc0170f7d072600b897c8387005c38a41bd802e4eba0ddc0170831064e00b89328313005c0c44005802e00120c0c01707a5045e00b881c8203005c47640ef802e2352045c01724e901f600b84ec80e3005c469405b802e233202cc0171189015e00b88b6809b005c4594029802e00a2024c01700e1011607783ec808717f42ab86450f461d5480484bd0af2140429686eb0c261c1400d85a106aa4c2c3ae86cd040606040d4401b8af214040de91f50b4100660b08cde802f006400d807d0086011400b804910f6228402b81db0aea07bc2388475241e016a024c01b00fa010c02280590376010c03e801b0092011421b84ab0449005e03e804d002e016625484a308d5013600c801b00fa013402bc043008a12bc2518224809b4e243f1401780fa01342b98017094a0eca026c07d0092011432982110f95011e77a86cf1dc5006603e83c303b6006c02b8019009a072408087d500fa01641d981170cba011c02284af244e38042ee85e5051a0b346ef880e809b01f41e181db0116045c30c801b04ea12ac2578193009a070a13ac043008a08920edc01b00fa128c1834193911a22ec882886e802f006c03e80570032005c9c48101019a053a045c01b054502062b980e080ab163c98a401b80fa006c02a80810766072404584af022e076c243819283b7012402192f7008a045c32e8bb30fce04dc1e482ce83930ecc1c141938092011403e8059086e0ecc1c187e28117015400d80810d0601f4024804500b210dc091811707860ecc0f0838306ae045c04580ab0fe9022e0248045086e1f8a040c07d00b212d409f83b30cb1016625481c880ab006c13a805500fa0f0c02c82e300b611d443d849510f9016e08b886103b6022a02cc8a110de12549c188ba80ab09d4091811700fa015409b83cb0786013445d88eb010221ba026c2e30099015600d80550246045c32e8049008e010c1d992f71e4a0f242fb85eb059e0a24243882b0de2201a02ac05700aa016402d8c1a809b1a94430401b891609d403e84a50946015c02a805900b6306c13e82f3091e006c44a88a108e6064a00dc07d0946129408b827d093a11fc30c801b00b60c140248043008a0134709866302be1eb46cc8d8d1f5a0fcc140887d08e6216a0f7c89503de2282184c98112ea11c44bc427d80ae015400c82bb271239945af427584ea01f4252827500fa010c02284a30f9109d613a804500861f0a13ac11700fa012400d804500b604ec2558437095e09d41e183051a9621ea13ac049008a121c6cd8edf081a3bc20e4c2110766194a08bc2750392163413a807d0086011402c805b0d02128c25784a90a3a045a13ac27504fa068402a8059049a09744134307894a0c1a0ddc4a503750c1e02185fa85c711cc238885a8423015c02d849d042109f61e5807c84eb09d49c4880084eb01f4171849d11f209f444882f310ee11d413a81c3114d0bce1e1807c85c709f4021804501ed09f603e84ab094a11ac4538049008a09f43678d8f08163b8a13ec043009a01f402284a5095636640b58ef484eb010c02284891086230a089c55f0225070e0248045173501f60e1807d04ea015402c824d04b909d602a8049008e010c02c824d004608cc46587cc84bb08ec011407d80fa010c024847f05d10846436844e80fb09d40e1825d00fa124c108407d808601249c6836700fa097427d87bd00b2016c13e908d0caa163428d427d892623e213ac1c30b3209743de8043009201f427d938d06ce09d489587ad1f5a0a0413e885b1f1a21f213ec7af0ea613dc13e428190de22ec3b2888c84eb010c024807d0b121f4c023805900b6423428d84f9044f177432941c384ea0a0412e81c3044e11fc7fd87ad1f5a0124021848b091e1f4c17188eb117622849c683550a9e4834091812d109a207c3fc42e387061a0c3fa428184ba123c02c81c309c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec41264323870a21fa163c4911e31034e15a80d2852b31c4630815f18fd08be4e2908d13a1010e2648151135e010c2b683d106ba43c47f482fd271a48e400183d10ada0d749c68589208a3f7c21d832304820d2c2f38e48823b1a0c08e4043852a08bc4ca89af02a2010c4e7850509920d74219857313a211c484492090d5626d40c782ed21da123c28a8ef880870a544e787fb0ffe26bc26481510c6e11fc24189b5157a165c87689d1139611c40214295935e273c001824a845f273c11d8151135e273c264860703aa0abc2828f0f0b361bd20f5c483131d0556247801123e1054626489a30ffe1fec4d7835708de181c1ee815106ea3ebc234815501721d643b083390e7e1cb422b92bd110105464d189af0abe11bc17b835703d60dfc38b874b21ee268c4d781510f4613ec4e78589079608ba0f5c9af134605443a284570e562204264860703fe1abc17b83dd08de0fec19e87fb0ffe1a641da89af134605443d184fb076e273c2c4822e82a326bc2af846f05ee0d5c3af871922720dfc19d81eb135e0bdc2af8719225a0d5c237837f01721fec3ff8151206908be1178f4313a108be039856b0b75044e23784b5096e11041da81128157066435180aa83bf0db431383d90eda0162055c0ab0332077c59e8acc83bf02ac0cc825905720c8498f861122561ee43d68abf1f5a12ec2b0885709fe2b1486b81b906ae3c5c4a181df103e048c23082c707b2188c1df419981560aec9ca89aa81570a5411780ab0fae269a055c22f06421ee4561819906ae02ac55486110476156c26b84fb22224902055c0ab02462d02117c555045e0a544d7800d05724c1453d8505071e4dfc3a5877b23d22814564894707c227fa1c7c22f052a26bc15c825916710e3611d8b3910450a5633f838d05760a521c6c67f04950e261ae8432845f0c842ff8199090a07a62828555097615ec96f87b10ebe1d5430d84cf03d208ba031c48500c504e630085ff134d042e2f58f24813f027c490891d021619740018462821724ac48e81391252180408585c7123d0e16372912a8273042c48f844311fa003430a90d70f8231ac48d89232636249a04fc91d11fa042c48f81391256252c494938921ae1a0c3e0891b013e249a09cc91d0cba000c0d0890a821704e4494810b1256187c33f8fdc821704e4494810b030715ac9bb8683207e073c84686c700224852085c927027224a4202848f030606343b1862321da0c947d880111236247481d84370fa2042c8e0910310ea248a0c1c9270a021254490857b0c2212147d3865e8273060c09c8927080a111427d85010ec5060e48e892b0c3e060a09cc38512460e24202848f1e4a248448e8f430f461d7c09c8f1b12350e161c483851e4a24821c2cc3f125643f40c683851236158c2fe84731f710e1661f892b0c2247941c24389987e24ac30883e3070b2474751892082733f4c09c80de8497166412543318b3208dc2dc432ba20211741ab81b8858f404c23042b384ae4a2c18f42938c4e10e2125c23b05e506660dc824b0ae603840cc424b8fae08ec2b98b6d2366269a068c2ad01a106e6125829314f606e453c82c7125a0acc514934514e61ee44cb42c793ca0acc1638a2885670a4c15942c78372305453c41b9932e0a4c53d81b91452076c125829314f606e451489e5056e3f9c49680530af640343d887550cc2155c428833b10aa2164163817523410b1e125829314f606e451489e5056e3f9c49680530af640343da87031fd90a4e4f286211aea0a4c33f8a790bfa092c16182c7125a12045144305892240a433f8a79060a28a44c489e4860b092c2c9817d125a07e44f2424b94ee092c340829383422792125c24b052624b453d832b14ea160430b830514f10cae4cb8a7b037228a43518a768527265c1958293145206e453d8db113c90cae19582938526300c53d42938526092c53a81e106610cae1498a29070a29ec19581e114f10e1653b86810f0e2792149ca77070a28a40dc8292870b092c53a899714ee300c53d86a3066329e42fe82838afe184c794424b932e29dc1258a790ad60a0c3768a7a8507092c53c81b90d4628a2125c2831452092c159c1b914f5092e61f824a850700341258623101a29cc1418293987e29ea141c623001a096412a80530aba184424282b70cc6174c42b424b94de092c18c8a7a8497187452d8a6f00a60a0c53d848304963f42141c61d1c3d08062bd8200837327940dc828309f60cc453a8387052624b453c86490aae1574159433183720a0c27f8501056729cc1988a76852706e414184fb222207820dcc61113ca1ebc7d9905709a629d449681b905623f141498a7885070acc1988a73070a29e4158855d050619244964385932e0acc1988a7313ca095c2b0833f857a2cea159c611087a29da0dcc9e50de61ebc72d8fb314ea06e47d8848714dd0a0e4f2833114e6265c12b833f070a29e441e832b10320acc5ef863f062e03fc1414385866229cc308900f13ca265c1c285d904ae18ec1c48a75170210845ef830f085a040c5378487082d0e264cb89e51f661eb47908389062e3d8402943898b320a4a1c2c5ff0c2218d410b85db0a4e29e41ec863b08722e043138a7514de15fc27f840686630cc43d68fb314ea0acc406833f801a265a198cf210d1e0cc42c88a78866316944cb42b38c4a) (ReplayFast.packedGroup 6 0x3c5a01fc261007e0d3412c83cb001a190418f811f089e0d1425b403f84b20984320800d079612dc1a2877304f6038c0268027007e016c1f6403f8ee6098412c8641001a0f2c25b834504f601340138adb048a20948a2811f066e0a0c01f938c8507047c94b8bfc809b038c026825907962b6c1228825228a19040068345023e310c35a938c848b0964320800d068a310c122427b84b22b6c15482450196054a062c25915b603148a28245104909861e584b883cb096413941bb8c8206ec0f28028847f0f0c249823f0e020d745fb876881e30f0c249823f0e020d7418d926b19e501fe1b3863f0ae2483c8608fe90f2a0f0c1c883e900fe03c418183a103264b240ee9238843309848f1421599aa05ac6ab421188ea11cc02941bf8dce0b5a0cec9c12445060684891cd00d22f2203bc0770d7a055a075c0eb1a9505464cf8151057626144b9824b0f0e268c10084fb0a020e1c4ce4151933e092c01682af130a30544b9411983060782086c151153103e6243800e81d70fd46a140e1856603aa069c47f01f2090c07080d3079612dc08c8ad3021a280208cc0f90486034c1e5858901c211fc25b817902ee0b8c568860305062b62086cc25021a09d2069c0f904862b6416b861115b2034c0294115856e03ee15a802c81f318ec23f80f905ae0f2c34193770b1215ac38585bb001e22249c0859c81f32b6407c823b23661f0456840f980c62b62070c6430d0a1a0c1218ad90bfa18440708ad301f244a44a440e181c21a0c1218ad90bfa003c2b18fb908ea014a07cc0f90d62280207cc0e10d06090c07c84fb070e280207cc4e900a5038623f80e10d06090c03d835d153e2c6c20f82ed1ef6291c1588a01070e1ac427d884915a1038623f879515b20b5c1e1835d01f2163c18e80e119e61b6207cc30f15a63dec7d08fe909fa15c456840e181c20f8450040e185ae291c56c846d01c215cc56b40ef9ef24832076c1eb0e8a1d2480584c281cf44743cf8693037240b42b185cb0ba243d206cc2bf193a00b206bc215048d03560d082c8818f472469885c280c7197403140bf8476067205cc6270a6d02be1588e5a807f109401f40ad8bfe1e62045c681043101c62a680c680cf00343d54061868a106a027cb0d00862c02025c21100e212c2020c569044636f201ec4a109564f7201cc0ef04ed00b60168e9f007235fc0208c31081a3a641e2802d1d3e00e46bf8041081a3a646188061007a0106025802d009e010474f404f807235fc0258d3501ae03e435686b9172500f60168e9f007235fc0258d3501ae00f4618840d1d32013c93c839a809f00b474f804b00830ecc69a402d808200e46bf804b1a6a00b401e81210956128474e8ea71d4a36fc0b380c31b823a4c09e8b07193602e41bd91a1065a0cec74c8ea90eae00da025c041009e01040258e9d007235fc0b384a51d4d012e0258041094200e4045404b80963a7c19c8c9b01723a941bd806725523702045cea700820e8c6bf406782760102027c13b1b81012e0a38041807235fc6fd8041007237ec0df8e93160e0eea020c1591b8100fe1a1838f27b500e601c8dfb00963a9c7a3815d1d263704583851e807300fc01c804b096100e6027803f1d3e04640258ea50072370409d83ab1a6a04f41fa8c9b078606e41be8e97068e474a01cc04b009e048c78c8ea51d4e115401f8e9f008234d401c80531d4a00fc74f8c0b07e63a5c1a390b9015900e60258ea7007e3a7c0278ea5008234d40918f1908aa04646058181079e246401c83f3015a1af474b82e7022901060918f190081013e01f8e9f00963a9c1778dc124064a2c0768d351d4a119c020c3f506fd00fe752804b1d4e00fc1778dc108aa0464901928b01da34d4233803907f24c9474b403f9d26109c74c844b080a3a942558e9d0232010409e808b007e3702020cea526b6326a01fc067181600fc69a802d11464d6c74b8c9b008202fc0598e63144233f2020c32d00821a2c8d0870f06de0b743a8404b815e128405780d50096326c05c804e8097035406c804b1d3103661d38cfd00c302cc1cd404b80963a5c0578061028e370469a8ea51146013e2528e9c809702bc03080d5028e370469a80d91d3e3a941fa804b1cc604642528e9d016618bc67e8ea906962d72025cd350096013c5f980bf073d035674f80af01aa326c0a38ea51a6a0fd40308dc11a6a03640738e9900820cbc93d40e780c2370406c83a7075a039c93d40d59d3e02bc08c80fb1d3210bc1d692cb2516035469a827b075249ea13dc02b1e620ea41d3929519fa1a641b792f481f701846e0802b1d3e02bc08c9253181601041978fe50d6602b469a91531d4902b694582930d79018605782ef084604ec202842f1d3e34d474c813d1936018467e8ea5015a0fd474f832f008234d4016827a815f0edc74c83a7076e3a641e38e9f075a37ec24780af01ce4a2c07d43c7876e3a642118dc11bf6056c1e2c3a719f90ede6fd83b7084637040ad925f19fa3a4c00e85df07770b6401143b7891e4a2c74f832f1bf6010405780fb9d3e34d407d83b387ea3a9207dc02d1fca1acc07d4293852624621d6c33907370e6c74e43a98082039c1d38e98815f02f4057839f9d3a0e7c67e43a38276059c6e04399964249f20e6c1cd09aa4bb48bf438f8c46113a1bfc45500a5015e0e38056849b)) (q (ReplayFast.packedGroup 6 0x1cec78b83f3137602741ab87f680b7016c39c82bb00b61ce42ad823b0af6184426984d70f6213ec28080f101a2075407e809e80b7156c0b3825700b6141402f833f0ef5016e0478167001a156c11d857b0c2218d405c84d309ae1ec43d687b50a021d5479087031f0e0ed402d802f055e07548b180b701220d54629886480b71b6c2ad8a2f00b60634982809f0c4a0ab411a8c6f0122462a05cc79d0ab608ec30884d709f6140402d818d013e189456f8092811f15ec341816709a61ec43aa8f87076a1b6c11d855b0c22135c27d91b30fc2091c00682b9260a2d0412b863b063e2c440c78821011e0b5409d8141191a2e445e0849f01720dec07c8df0811f397404781f506f624c20b3c6830002059c040cf5f0101059e11d8c152366156c11d86111206024c26b81a509f6020c0ce40f38a0a08044c34081931a02042f040f18ab60ab417840eda23e4a2c0a740e7890a039a072c0010d09032693b84b4818707ac79b9002814300044a84073855e00040e0868500e60284061933301920e0c3e082bd21ae14d45788a8d01462bdc071c62502de2c4206dcfb3060e2bda064c0010d0a02841c180010d0a193c0e080a1062e01cc12b82b306e618448658bff20161ed47d9912b090e25345ef8ae281871844157933306420c5c0618aac814300043428073038226ac03e85e31e4a298c4dd407d8c02184431d82af266626ec05085770a4e26cc1ec8fd91e3e1bbc1b5807c81430abc99989bb0c22093c05089b30187121c33187ad1e420dcc86440a18c4e095200dc47305f1000632e8003003600044ea865d0006006c340867f038227f42fe82b10aae191c3cd8f391e6a014c40282a280e30ad45a14031854612cc908818a8037000433f865d0006006c5218001092607e400d809f0d0219740018a41046e18842fe82b507e20b2c3d187bb0319006e340867f0cba00c40e2801b0cba000c0388563018501c6340849303f200c432e80031286006c32e800300e21b8a018c01b09261974001867f01420d4c33f865d000626b433f865d0006124c00d80a10afa076431c863d062e014c0188307047e2b1c18284bd0a0215641ab876f01b500c61588557069e1b8437f877900624f2442881a502e60ed405c84b2814307e40508397062e0f644a280530bfa04b430580c3847e0c12050c1f9120101c6091812d058e014a00dc49303f2197400186810cfe030c00d890113560d4c4d6401b80e21a0400d839707b2030c24981f90cba000c4a1823f014206e4029856304d60a8a050c12d00ee2a5c4a64077825a0ac424185e90f3649b4292807680e301c400dc0c3092607e432e800300021a0433f801b128a2abc2be823f03721564050805306ae03b2050c23f037215642c981f9128a08dc31083e905460d9c09180c9158e0604050830f0931032611b81d904121bd45a1808c8037155c158825703f218842c98d75047e05f40dc893b020e3c4c30a80530f461e6c0f782a306ce40243aa8f390246006c14b894103a2083c4b340c3892607e432e80030c420004340867f013e164c5208a430aae08dc15a887f03a60b2c0bd87a280ef148c78440718cfe1a0432e81c4800326240004069855a0b5416940018002030c038806909260142034c49300ee000403880c30d0219fc24d80c900d242448e68c728193126c64381230e0244ec12380f1141101c600080e5092600040718fcb0186000431e85450cf6177406484b300e203ca061c001094e12bc0b380c302d1089e15b813b0ee505a62c9854b075d030e7e580c30152164c04382aa82cf059c37c921082cf04bc09f826504b503c683980bf097e303449a40e58936262412440e38b260aaa034d13b0003000403482c50cd219b431e80e3001a096415b83bf03b6207c27780e502a601641f6923905d64bda071c2c300ed000603482c5058619ac31e865d01c6000429e881f01e104ce00181b881e3000c4ba40e982ce05a466240e3858601dc03484af0cda0adc8d1886304b501a6161829d053e01a409d831f00ef24944ba4069924a18f4340866d0cd60b0c09982a1053a01dc1628247026e048c334867f00a603c41df83d9044e48e484891cd01d201a496381b90b4e038c8394227848e09bc50482b520e503c633f80f1247247340ca84b280ef01dc928828f096503c618487c281d348e48e6815701d203c42d5839481c717f4305405b89f6140407e400b8016285c071805b1435038e0058a1701c630fc50140e38016285c02d8a1b0d02091450c856b01c6089c6d942458016285c02d8a1b0d02161c2fe89f7048a282c24691cb0cf217b42f593a913d6158c23a86450f421ca4003897b01ea0c7c1308c5f13b61a5c3994261850a0b22122c00b142e016c50d86810c7a120c071870b20b227aa071c00b142e016c2498a1a8017002c50d84930016038c00189f681c7038c50c85fd0016286c85982671429038e0058a1b0cfe038a005c97b001627dc86b89eb0f3a276c27281c91415002e0058a1880b7016c3088a0b090a091450c90a513ed016e02d8a19048b1a0c071d38912f5016e071805b0545038e242848714161254501405b8536048c37889da8017016c5058485001627ac4fb83c3129642945018617091e43ac50a405b8af60a6c22f89da8023123c1838fb1064a004488b82e9086e4694259404d8ace) (q (ReplayFast.packedGroup 6 0x42498fdd0e161774063897281af032c4c180d112ea25fc00489770002110c2498ef50906118c4bc40d18196260c30f800109224e9a065c975006e18444c080cb1d4612544bc40cb806e260418c8976818f47543d0872908ea0ec4728888709f60bb4902800a80eb05547d88325091e01d2040c037010101c601b8070818700dc06c40c197d2030464581ed190103060f981f11c5502fe01b8a26815b02b42bf85cf0f1902e6157802c81573cac331405f8b06017a034c2d300d20b6472b40a185a210cc16640818b32039203ec81b231d01be12f81de80bb12f42bf861a80b7256c9688a12806f016c01b81a100de01740e0406f806e016c33a8c6a80bb00dc249806f006e016c9c4822b096a12c40a4805d210e194c29a86730c422f4c075897480bb016c01b822b018201742cc93a11f3a18ec2ee86510ce619dc2a1859501ae020c01180bf0662120c0bf405d806e016c02e406f806e016c004805da102092a02bc621141d00de05580c700fa028402d8081122e4e5432c86570a6a177401b81e100ba112c037899f0476008c987805680df017404080c70172065202bc4a100ae13cc549895280bb016c0408917006e02ac0f0805d26f900de040805b0142031c9ca891700ba030c2ce88bd061a2ebc25c806f27aa00da061c07d06ae020402d80a1018e4e5448b80ab00ba02e40a38179027a026459b80210616032c23f84a101fa03ac2bd848f01a2030c0798a3c8197121477d8eed06ee3b6205cc08100ba016c25c80b90196147a05cc05b122e03c445f40818102016c02e80b9096e11fc15d82ad0156031c03e86112666038c86289868103028408e82bb0156031c050808101560aec15680c700fa4ccc4c840b9829632440a5805d0142016c05c84b1117a167407c80aa817302ac05c848f03c102e623f814b01560174063807d0142016c086856b01721672086c59d061a01bc9ea8023047603f686389aa8157031c03e80a10087010c4e2405d80fa031c05580430142017402d800b057630549ca819e8157016c03e845100ba02ac7328611220a03e606380e280bb0f2c063805b014201f402e85dd078634c408c80fd08de03e476b40fd876a04344cf40f982320bdc4e1846f0476092c011931126ca165c77e81c709e6270202ec3b5018e01f4050805b210e31ac32b8d3101fa24640a18113023205240a680f9026a0434237805d045904360a0810c826b4dd417b899e81f3363407c8e0e8227016c84540fd80b6195c15d807d018e016c32180fd008608ba07ec0a100fa031c02d908718d6046407e84ab093a04e409a89c30226267a09ac0a1018e0ed402d908718d6046407e84ab093a04e409a879d028346bc4cd413580b6421c063807d014226340898984823306e44d789ab0f3a261a07ec0a100b6421c69880c70272195c1568c6b00fa11440758199037226bc4d58485266607a451e40eb81d620da068cb61147101f603e80a100b64e2406882bb1cca4e5402989b7137e054488189ba81a3016c9c4807d131601f402d9389014226dc4df80fd272a0ab409c856b01a2184408c81350f1e1e347908f0b1cb6060c0394135815a18c44dc84fb23ad046603e805b2712028407e80530886060c4d840fd937e26dc7af89ba81a30f2c06840f982b23732068c05b27120ed403e80a101f22bfc0688af081f3016c9c483b500fa02844db91af137d03c608f866681a346bc4dd404b896e12c45518bfd0242012a03ec0d100b64e2405081c90102294c02d9389039226ac4c8897f14ca01f2071c05b02320542068c2a301a2016c9c481c9024604d409880e3132a0abc05089af03aa260c14b86f50ebe3ebc27d81b711c5038e050805b27122712068c05b271202844e2805b271202844d789a3122e15cc8f28361136a205c30a8443028a20e41c985d7139d031e02d9388817342c41869301018d028602d908c8107091c25f802280b71a0c02d80830141023e00180011489020e041805b000600044ff8a45055e321415e87c104ae0e34561408380b6000c0414073890e1214069405b8d0601cc02d81c0810707240554073847601cc02d91b3001615bc3eb838312e101ce02d81d500e615ec11d84d323661ec400580f10e7101ce02d86830381016e039805a80bf0abc3088f890f5a3c8486587b11ed608cc8a5815b1905016e02f868300b6023c308809f20ae024c4c881a504ae0e0c15e87c10aa6297442b84fb09fe020c0c6407380b61a0c039408f80b61a0c039808f00be016c308868301a20c5c52a80b926a1034602f805b0d06023c00081bf225602e612b8383057a1f042a98a5d10ae02de27d84ff01f9023e02f805b0d0601cc4c8405f80b61a0c02f8c15011e2414047861120ae160c04987b10f5e1d7c7b587530e760aec4e381a50fde1fcc39c89c30bfe158404184fb099a133c3188191066a06ac366809d0d15023e12f82910f722db415c85350aa615cc04784bb016e1ec40718a9b164625940e9861b03922bda05bc61120ae44ac373848512ad023e581862502de09ca02fc25f00b6184434184bd0afe305402f87b916da0ae42a985731f121ec40e480b710ae023c4af40b7897a138427f85b9011f2a5463c8af080bf091c3eb857f097a1384308851527463e247d087b10f5e14243af8f6b0ea63a244e189050bfe158405684cd0392) (ReplayFast.packedGroup 6 0xab405c4045a052011202ac495008b01540c08045033a06ac243809480ab011424181aa808b077c058805501de040c0c88025033a188431e800d008a0e5a081c055024602c40c581ab01de060431990ca81df02c40c58055024603bc0c8852f225503be025819c816302c40ce82c12276077a058c0d102d501560ce80550342064204ac1910097188402540558356121c1518181035618640ce8127016202541878055034a198c0818740812b049c0d5819d01de1eb47d6920d06ae040c0d2809500a9040e29881ab024e18cc0958261040903be89381aa812b0aa40d583df0c32104420b8103024e08fc0be81670786025419c8619007645bc0b280ef0d8214a47b240959ba20e9c04a84a71ba502c60c08127055206ac1ef8619047e05f40bf82851ff61df43d887ad0f6640247d686bf241a0d5c0b383c3016210443c1833d02ca373c7bd8dcb07e604320b2c03b22de05b2058c181024e06ac0bf8ffb0f5a3eb4906835706b60d643198619025606640588690825706748998f35031502c60d583111ff61ecc35f823f0332069c0588105013a05d40b640b182ce0f0c11f817d02e202c401d82471b69049e15481ab07be18640ce823f02fa04b40958127031644cc0cc85830cc61a443d881a51ed61cec0b2809d082e3f8c187832f00aa05fc18981a71ee90aa60d58619201e1ebc3314153a472054a102c1991a5a06aa058c0b1040a418206ecbd70846037214bc2970f6e0df41bb8c6c85430abc0f6429f81a2008a13cc2b5055e08ba13bc37321a909a60e985ee84c70adc01642278002118a0d0c001034100fe01f822721f508564dd81f7137103a638d80e9042903560fd800101a9080e238910883ef0f2c008408388860f6c47783fe800f23bc003404b81a23a0a018c48b079616244428031188602a201ec001098900de075861f0c4200040fd8671058a00dc25a8ff3096e130413c4037806e0f2c0bc803703f60b14338866f0002187430f84b10096011c7da803c808f00041e58365096100de0fd80470c4219c400081f704c6089c01b897909063bea023c26303f6188430f9143058a19c400081f70382002410180830906376c02381651a2e0e7425842039b42120c041403f856e00fa0fdc001171d07de310861f12ee0adc00080fb0c42187c11541438ada123c1c48a9e82831d5436d823b0a6214a41ad935d1f0e20ec7d2407583ee05040a18a3700ea274c4c283170b8e003a0fbc1f7028101d651681b9028211c40a180e7146d004603a801083ef18140dc414380023f7431089d281ff30843c740eb80023f7205ac363032502360c780f51609016e63e8a13053e0234118823312b6162c07585bd00b615a457a84ff016903ae4df818305422964158802d10fe1e843a985fd011a08cc4ad823104ae0a7c27d80b515ea1ac457d86130c62110416c80eb253a09dc0a68149115d03ae0c182a114b20ac4016829f137e003443c826901d6014a05ac18305422964158829f10920bb458d82a9152102360468afb137e095c0c185fd10fe0a8452c81d50aca0ac43d186db03f61d7c0fb818f0c2600b414f89bf001a230413b80ff0292050c029820325822bd427f8fd305ea38a405a8ddc8407060c43f87a10ea61e8c2fe8023053e13ec1018c6515ea11041eb827c811b060c2fe80530c4a0a7c2c282a114b207540c18565056226fc00688c10046309c3d1879b0f4e1b6c79c870303f618a457a8203070e13c44ad82fd05ea02347f686d70169080e3af82a114b207540c182b109f6080c7d786dd15210a7e57f805300060a7c11d8a1300460acc57d83870406060c1508a5905622bfc0298003053e284c1598afb084208ec1c087a30db607549ae80910556466c29c918b077a0e52159c1830542296457f82b104760b2a155c09100a6060c12d8a9113be16746279295163e10842bc8afa8543060c15a89bf056e0a82154c0df00a50a8663e802c853f31f404142979b2222ac6c4416b84c20bca00cc16b003100ee01d8c0685270b3420f82d085230abc0fc4037806e0c22147c037204d013e01b804e850b00dc17d4243806e090a141c03714cd09ee01b87de84df00dc518426b806e2b82133c0371301099601b916484c300dc839425b806e1d1a12ac03711ed092601b88b8848b00dc45a423f806e239211bc037161908d601b88f2845f00dc4f0422d806e2842115c037140d083e01b8958841300dc48341f9806e29320f9c037132507c601b884a83df00dc42341ed806e295a0f4c03715ad078601b8af883bf00dc4e641d9806e2b3a0e8c0371289072601b896e838f00dc57641c5806e29b20dbc037162506ae01b8ae8833b00dc5114199806e25aa0cac0371549064601b8b14831700dc5344183806e2c020c0c03715f905fe01b8b0e82fb00dc474417b806e27420b7c037137905a601b89c882cf00dc550415b806e24da0acc037151d055601b89f082a300dc4d04141806e28d209ec037153904e601b886a826b00dc579411d806e297a08cc03713f9044e01b8ac0821b00dc56540fd806e2b1a07cc037155d03ce01b89ac81e300dc52140e5806e183a071c0e301ca3abc1fa8d3681cb0fdc1f98d3a81c72e7475a40d9859a2fa2066d16b019a062a06bc0371939034601b80e48197000481440c7806e035c068897512ee260406589830c7a)))) (q (q (ReplayFast.packedGroup 6 0xee0a88059001e05547a5815b1d0e1ec47b587af0b0600ec2438f7d03721d4c807868d09ee0bac271813c8077055402c800f090e04e42bd92df0f623dac3aa81511e96056c17a8f870e760cec01d405982a2055402c8f4b002a056424280d90cca1eb405acf2101b5016602c808102d5016600a815901b20554313848522561ec43d68f6b1f5a3c840a8800d04ae06e41ee80db056e3d2c02c815b02461cec230809b06aa123c05a40db9e6a01d206cc57b0afe07dc09e40d5856a05ea043d21108a6021c15340c982ca0e4205ac0d105b902960e68b0481130d743b4808880ef110c30a860107b601dc31884fb01161ec43d787ad0ebe1ca47d6820d07f62d8c09a82ed02de04dc16b930309b5022e202807f848644aa03bc4430c020f6c202878f0f1a3eb479087271e162d8c1fe816f01ea13bc5ea81ed055a090c72d406d9c1e057c68240658f92447c3fe403197622ca403f4027862a0f340b08296802b00c479285eb0bee178c24582a306ce3f6414d80150c7e0204013853f027604fc016831f01ad00c679285eb01d617dc2f183671fb2084c14d80150546122c31f8081059e0b340d9828d004f10d40644015892a0aa410282a3006201948488213092e062c0bf806d004e005405a8327070e43648d3403185520a8c1028085002a034405a836709160a6c1098f251fb204c41f480310bee17ac13f911f022e0b1c0ee80a50966062c09d8c63027e01dc1738b19030e06cc06b80d880ef0b34114828c807b1214243822d092a08aa004c0370002002401680db0f0e09e2004c08b006e002406a8047006e00043c38077045e08b4115812d0906124c01e813f1bb5022e02385fd011605cc01e408b8b82011a004c04701161254004410b83022292045c00117da123409f84b4808f00dc249808b04ee00040fd90b302c60b2410f80468117022c0bb810b0926059a0cdc19d033601220b3c00101a212c2085c00104ee12ac94b807e816b059c08580b4803300645d941ab9a5e053a0b1c6210355006600c8cbf02c6358a10dcadb00d5086615a888e826704cc01640fb810203ea0d7c0c30476092c01180290582097c899812f027e04ac11083ab051208640d7821d04360aec3f292cb05010886143821b17ad015e110821f05d2109402b42f58d9619920c9c09506d2064a179d2390c9904360b28388818f158c1b84029805200dc0634029805225e44c189751d72099a022c10d008907de0fb8044853f166414f414382860112023c0470089075e0eb804485270a4c02240318062011201fc03f008905ae2cc816a835b06b402241bb83760112020c041008909362cc824c85e33fc4022419f8b32067a177ca9f00890bae81b80448117022c02242e79fae0112171c2e300890b762a380448207040c02242d78652011216acc9300890b4e647804485a32ff4022427d84fa0112165d38d00890b1e23e80448097012c022406780ce0112162c34d00890b0e4888044857f2c6c02242bd8b321d6a15dc59926c901ee03d8044802b005402242b98da20112159d20500890ac678d804485573f7c02242a994a60112147d3bf0089070e0e18044850b36f402242839ae601120dec1bd008909de61f804484c320e40224247a3760112120c6b1008908fe3168044844f365c02242059f220112101c3c10089079e932804483bf40fc02241c1a08a01120dfce55008906ae72580448347144c02241a18a2201120cec50f0089066e2868044833316d402241918b6601120c5c5b1008906062d7804482ff16b4022417d8b5201120b8c58b008905b62c4804482cf161c02241658ada011209bc569008904ae2cc8516824f0f4402240d187960112066c2410089029e2df804480ff170c0224029892a25dc4c1848b0052121c1688ebf01a200c601882a3010a3e42014c07f024e12544bb84870b2e122c1b382670bfa034423283e9079600547c885f70bd60fac17e80a71e36159401480cd03460f3407389ec80ff122c1b3849500fe049c068846507d215a42f184970335049e14d80c2821b1b4406141038b121522080c001190903be000840e80970d7402540e7856a3aaa06dc03701a9032e4ef828e8173000414140738cba01ca05ac001239501de0009080809b0d5c2c186650f5a3eb422c85d50ba20132033c5f103cd015e2a08066809715b421d4045816a015c566803700ae02d4566804b008a290400080b9275a2ab480980768173015c05a81a1159902d60258485019502c61b7847301cd02562b881970169012e02584950129012e025809580ae014a025c05713f6025402b804b1599025602b8aad0632011202bc0570172025405882d701970c8c02240b180ae025405880cb0172011409b8101055a453c0e0879b22663c2c9a9894c8163015c05c80950162292c30c81bf008a181420940cb8196015c05c858308be0112065c057017202540228605037e42bc88540578196000411380571fb9032e02284710002025440980371496120c2498efa8173273c02280b915fe204c53582b50006098a05cc29b14d602c613b8044812b12540e080cb012a2bfc0658095008a0ad4101879b0d8a29ac0018471033e0b0475e4095808a0ad475c81c1012a1eb4347914e812b125406d40559afa12ca022c0d1033a077c02282b71fce05aa022c18b008a064402a81812666) (ReplayFast.packedGroup 6 0xb642d34001803200840008007003a003c1ae829300c20afa00ec021000e05b4254849f003a310c1b7859f004a45ac631805504490096013811b01d9008600c8c29000e0344010816d06a20d0c16282d122ad0086227811f000e011c00c802106ba0a4c02c82be8043113c08d811f000e03440b6801d003200540078021004a45ac3bf87c906ee01b46c64025800e011c00c8061117a430c09b80a08043053c01d8157053a008200ecc29095612b42508275000e040a00ccc29000e034400c84ad0942040c13a4019800e0344621801d0032127c06e80571d7a0e941d38085004a003c04c85511d65009600380d1002a012c06482b90556011415f85f1028a009494d84d504e5006600e853f003a0064621800701a205b40fd801500a2167c030835d210a0a2c1588f7b00e630640204051803201440428007057e003c04c8026803b310c08d927702224a2c227801d0692001c15f834080770e5401d405780a2127c1dc402198520d242d588bd0ea209d416a8021004a06aa01ec007008e30a401e83490b56113c13a811b00c2015c113835d00ca0aac02281cd052609c40a283b880cb0d740038165008e0344614816d093e01ec96482b11ef60a14111914500ea306202bc03d00c2005402b800e80c30d24227811b185209d42d5800701a2310c0b68059258e315c45e8751252a127c16a8021059602a48a2822080b3001c0688059093e01ec1588f7b050a090467d4059800e0aac052804480af001c023800b017d00f600a800701a2310c0b68441057e003c02b803d0017001c014800d045a08ac23790e716c6002c3a18137273d015e0078007008e02e4065823504aa3bac76b8333206a0bdc05e82371c460484171403d801e0054308803d220a07a201ec601002a001c02383db007a022c0b787b10f5e00343af87290ea618c427d82b3026a0bdc89c808d07fd00f600a8007008e11bc03b403b8b3a003a01bc233039100ce0b6916b27020b4a017ced919620de4776402b92f20c1c4dc402383e64ccc0b7401b8cba01d2009c13526660472003c02f0476006c00980070af602040b5802300560ab47f384d30f621d547c3803b076a12e2017c01b002602040b5802b055a3f9c133802f003602040b5801300560ab47f38ff30476008c095801304b2001c2bd865d005e006c03a86650f621d547c383b50476008c062821b15b60af40328089052a0dec007402f847600bc01982ad0036004c320808102d6008c7f3812b04ce003412c810f018a0d1410d80f6806700bc156823b000e15ec019866505ea1ec43aa8f87076a00da01dc06b03960794133403789f6444400d80130a0205a424782590966086c14f40338ab608ec00d8013000e1214105803309ae185c01e830703c100ce009820b000e121400d84fb222214040f0402f80260204015c26300b1006e00982b50102045402c4013802a001c00d8013090a00ac05884cb01e1004e00981ec8057001c2ad857b090a00ac15a85c48057001c00d802b02ea15ec24282f5201a1ec43aa8f87067607c40f791a08057001c2bd900d0f621d547c383b50f6a1c0c7b5848505ea003c11d82db055a0ad406b802b016624fc04f827910c613ec5888387012a09ea015c57b201a1ed4381823b05b60ad40f781f10f621d5424282f51f0e0cec8d0401b8af608ec2ad845f0402173c017879d055e075437e877700564ccc8e382db1f0e092403c817500f9001e0048007006e00ec00382b50aae00cc325879b00360054374401b800e0ad42ab80330c961e6c39f87a300360dbc302801500b603640a0883f02ba1702019c007006611c406a40338036001c11d82b5148a075400a805b025a3cd40c286f515861b6c2b8913e8037001c11d8037001e00ec00a8007056a155c02d821106ae006c3258a450f4e168c6b4803280770adc07d4007806e00340ec8003000e0ed402b84b90476008c061803b0c820adc12c80c515b601846218b26818700dc0ec80030476008c00383b500ae12e400684b70186190415b8259018a2b6c1a282bd0111030e0ec800300ae001c1da84b708fe0dbc0e2826f01aa07541ee812d0185015e0ec800304ba05e401b80bf04ae086c0a4824c800f02fc01b81d90006001c01d8f4b033d001e01b81d9000e005402d83dd00060dbc0b580db047611fc01183c30d0e015c7594007800e02fc00a81d9038e0f6c03a805b01b700dc0ec800302d63d2c0e2826f025a0754061cf351e12050437a400780ea071c01b81d906de00ec15b825903b6016c06587650e861ca40034037806e020406140d5802a016a01bc037056a020402c4037806e076401b800301aa016206cc79b0e7e1e8c15a826d02823c4201dc009017e002406c857d039215e40db8fc500750366004800f007602d400a8183038a0764438874506ae0c1c0db84bd270d02d600480be80eb0054121403b8012071c0e2800f002a060c1ab81eb0e92402c79a400f8076003c004819480b306bc016403b80b200ec03a82b5001e0adc09940598012003c4d1403b8012003c2fe82b503aa309c3cd8f391e1e0054548400f801e0c8c01d400f80b200ec2438485002a003c2b281f7151617f40734059837200ec2bd860500b21374243800f002a00ec2ab80e715160c1c4f440598076181410c403b80b2003c243803b225600543d680b502b1)) (q (ReplayFast.packedGroup 6 0x7fc0d484eb05be0b84200860d08f500660038241070e04d427d85611696006201bc00700760022009c007003a00440048053024608b401881ed00be083c150800d006e004c01dc57f03ee0782009c00703da075400486010c2209241228f890b9e45ec3d687250f1a3c84318825309f617641c381e1015a140c00982b305da0ffc0ff86b31fca00e60ba823905b500de008801d00a6048c1168031054207b40038601001207a42bb825107b61844122801b00fe04a43d7900f0ea60bac103868d106a13dc0f080ab0a060c4c11c81048063001c30080090c220034899881f041e062482b809303d2006c3d782eb0886403c3a981e10c62138c346401d803a00440048031090a00ec3d68f21006e003c2378047056e3f9c08c4037800e0024242803b01a205947f4803507120bb402080370f5a3c8401c4037800e0c04048816506c60024242803b007a00dc3d8818f22fe0ab436d82c3046207d2020c00702ca0e2400484850562123c04286110cc61eb47908039008e095c02040479e6a03c2020c009090a184433187af0ea61ca43d68041266604b414c82ad05221734041404183f2047405b84f680733cd41174031800e03440b6801d0022003400f816506c63fa401a803100ce00e417e82f28073001c04b8165001a0c0401c92b3036209f201cc0070bf245fc0534031800e059406883630c820adc10180370b6d007e003800900c2003c1ab846f03a218442c190570ace024c0e987b100ba1d740d280fd09760a0c089401d802200240068485003a00c412c82b700761eb47d691010072048c035913301c2007c0408152803f007c25380e880734404037812300c900c6003800907ba424c24286110c0243141f7800f051e1c94068835d03ae0bb444383fb080207e422080f5091e34f41778c4b081100760088009003a03c40389332803b001c0088009090a44ac3d68fad04b20adc00e803100ca048c58b8143010900c60038009090a44ac3d68fad003a0adc3d88f6b001a3d2c03781d1010a03842c1873b08b60bbc04d8123094e007a00ec009090a003c195804d024613640e84011803a004401882b5007100d600382268063159401a825700620ad443f8041046609a2020c0351e9603ba01ac047003b0104008c0070bfa0124018804b1fce0ad4613879b1e721e8c36d856502e2016c30883231e52039c23f80730a560344008801d0eea014c0918b1110c6063c0fe8091006a06d40cb82b115de244c268404b800e15942fe805b0646039c03980d100222832024c05b000e159430885fd01ce44a4191895503ee01ca018c049055a0adc01880398bfa309c3cd8039011d012601880418c22012443f40399e723cd2018c05b056e0ab42fe8031184e1e6c7858f3926a6291c03d80ae8063001c2fe805b056e03442b28011003a001c02980d10022123c15685fd184e016c3d087290f461d7c0ea823d165600c41588aef001e08441064031800e123c15685fd184e1e8c36d80d102da1594006823f09f6068c0d0803104ea2fc2018c05b0c2203fc31840198062132400c8038807744ac0044019800e06640c8817d02fe2c1401e81490076003c123801880732c44018c007033200c4139825904e200e40a3813b00fa030201cc05500d100c6003803102fa08b4020804b00720462020c5ff001213ec17680411a3611fc3ac8f0b225500e600384c9032213ec02784b3007211fc389800e809f04fc0a4807d01c5012e003811907ba13240be84fb0882127c02080390a32003a01cc007032205fc1c5836300760d7c0a680388083132417e9085239100c60188041008f000c02b40418062157427d825700820adc9e88b3b0f4101060038199032213ec036884905da00f40204031800e13ec01880df001e05fc15a8e75109100ee00380c9072a0d7c94d40318c0613ec01882ed10920ab4588803a8063014c018804680931e6c7859350808f001c17880458162003a020c257162220640a483950032003a018c031007b2c440a68b048063001c301819109f600c401dc61104e6093c12c8071042e2752018c611055a052c82587a10f361d4c785866308fe12cc2208c64801302d40288015008200f40258009008e00c436f800e8063001c001848f037e0bbc06681c28013001c01e804b0012050c0074009800e00f40258009026e189c1b78005007500260038003007a012c02080e5009e00c40078049008a1b7c023836d056e03447a5800924d22c4406785a6808b001c02083dd007a012c001804f006201e4007805901a207dc25c804508821bda024c00700b2010401e804b0006013c018800f01220dd427f81f7008900c6003812704c2025c343800704ae11342258049006205340a38adb0a3d00f6202803d080a010403a8007017203440b684b902ee05e417180591ca6003c1ae81bc810b114413283dd01f100de43181928013002401b4075801201d2040c009010d01fe004807e80fb00244ee405b8012016a01fc009007d010e004804280f7002406940798012032a027c009009d01de00482fe80db0024135406b801243ea032c00905490186004825a80b3002411b4057801227fa02ac0090599014600481d8809700240e3404780120712022c009036d01060048182807700240bd402780122982012c009135d00860048ab0803b039c0c64019862a) (q (ReplayFast.packedGroup 5 0x83400381f700062bba009c00703ee0632006c00d00220004004800b001e0014313821100b60ad42fe80c70f36459c3d087290f461d7c00b807707ba000c106802680230004004800b001e00142b182110bfa004402d8003008500467dc802b172900160038563000a17f408080e701620852006c011000e0024005800f0422003401f8028801b015475e400b8036001400c81008013004c004801b001d0026003836f0012004c000816d01a2123c0fb800305ca002c2428033005d002e0048053006e0782001c007091e03440b6801d026e079c17181c103422d740bc88df09710006003800100b6014c30880730cc61ebc3a98003002607a400d84f7001e002c27d82eb03c2028c0f381348007000402d861100e6198c3d6868f219e014a000c0070002002430880130036003c1ab808500ea4d4488287ad01e603e47d6800d205a07ac23080f10246007c899803e8003001c0108023001e09b423f80250006034400084b0804b0114011c0210036006400140218042003c00d800500320092010c2b50162041c010401d803a1134000401d800e05dc0118031006a00740808039056a003c789879b1e1600547d9802b80c612140154039856a003c1c28f12803b001c018803502ee049c259847f003900d601a8015002500d60038177004500c60bb8007002a0014011c0d10971007619181008037001c0b281bf03be006c0e7848f0385006e0038035012e0d74068816d037a00040bb84b88033001c3088013000a21fc3cd8f0b0aca17f49a8912b01ce08540394013800a004c0b7800f0012184488280f2802700140b78007001218440098019021a0594320800526a21ec47b582090b06024c39d8233034a026c0b682ef006a3fa4101864d0286129c04b86a103c61e4c1cc81bb0332066c09781090175006600280d7001200140114013800a099a008c029000b004400e8013000a0782009c0070022007400980190c8200243088053003600c47a58b81025e083c04981a5035a07dc897401b80220074116400580220074116801100123ecc3d78753201e1ec47b5857f003a004c00c861100a609147a5820f01261cec0d3809d000a07a400d84f724b61a32002c007002200247d987b11ed600742bf801300323d2c107873b0136014c313848f0286042c0078005006f028c09a401980a6002411681ed2196017c37a900b041e1d7c3da80191f660782009c011001200740298123045a00c40f686010c22092412282a103aa017c1078013088e110c0f48129024a00dc7c485cf22f61ec43d687590e4a402479082530bb2094400c81e100721a747f286990d161d3435986890d9a) (ReplayFast.packedGroup 1 0x540008009056a002c00782110ac60014008800d016200b432580530bfa0adc3d187a11f721d7c3948013047a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34669 : (runProg 6 (evenMask 217) (s34669,get4 s34669 0) p34669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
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
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h28 h31 h32 h60 h64 h78 h86 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34669 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4312 u26 26),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,(R Z5473 u27 27),Z1129,Z1129⟩,⟨Z2161,Z6550,Z2161,Z2161⟩,⟨(R u60 (R u57 Z2949 57) 60),(R (R Z7457 u31 31) u110 110),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4567 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1384,Z5675,Z1384,Z1384⟩,⟨Z2413,(R Z6797 u31 31),Z2413,Z2413⟩,⟨(R u112 Z3298 112),(R Z7677 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z5198 u26 26) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1744,Z5837,Z1744,Z1744⟩,⟨(R u60 Z2671 60),(R Z7006 u31 31),(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3617⟩,⟨⟨(R u1 Z823 1),(R (R Z5325 u26 26) u27 27),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1949,Z6206,Z1949,Z1949⟩,⟨(R u53 Z2819 53),(R Z7257 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4353 u27 27),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1164,(R Z5502 u27 27),Z1164,Z1164⟩,⟨Z2221,Z6610,Z2221,Z2221⟩,⟨(R u121 Z3038 121),(R Z7484 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z310,Z4616,Z310,Z310⟩,⟨Z1487,Z5703,Z1487,Z1487⟩,⟨(R u112 Z2487 112),Z6858,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3357,(R Z7763 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z590 68),Z5227,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u103 Z1803 103),Z5974,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2721 53),Z7076,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3692⟩,⟨⟨(R Z915 u86 86),(R Z5361 u26 26),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u103 Z2014 103),Z6274,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R Z2880 u64 64),(R Z7291 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4404,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1215,(R Z5547 u106 106),Z1215,Z1215⟩,⟨Z2242,(R Z6674 u110 110),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7557 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4647,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1590,(R Z5777 u106 106),Z1590,Z1590⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6911,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3467,(R (R Z7796 u31 31) u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u78 Z683 78),(R Z5272 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u68 Z1851 68),Z6050,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),Z7149,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3735⟩,⟨⟨Z968,(R Z5403 u26 26),Z968,Z968⟩,⟨(R Z2056 u48 48),(R Z6346 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2909,(R Z7361 u64 64),Z2909,Z2909⟩,Z4200⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4484,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1276 121),Z5576,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2321,(R Z6730 u64 64),Z2321,Z2321⟩,⟨(R (R Z3233 u31 31) u64 64),Z7650,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4707,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1672 1),Z5806,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6940,Z2613,Z2613⟩,⟨Z3538,(R (R Z7829 u64 64) u110 110),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z712 15),Z5301,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u117 Z1905 117),Z6122,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 (R u22 Z2760 22) 53),Z7192,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,Z3782⟩,⟨⟨(R u117 Z1065 117),(R Z5429 u27 27),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2100 57),Z6454,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2932 121),(R Z7410 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4278 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4322 u27 27),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1151 u31 31),(R Z5480 u27 27),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2194,(R Z6566 u64 64),Z2194,Z2194⟩,⟨(R u121 Z2977 121),Z7462,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4581 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1389 u92 92),Z5681,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u112 Z2428 112),Z6819,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3319,(R Z7683 u110 110),Z3319,Z3319⟩⟩,⟨⟨Z522,(R Z5207 u26 26),Z522,Z522⟩,⟨(R Z1762 u106 106),Z5858,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 Z2683 60),(R Z7026 u64 64),(R u60 Z2683 60),(R u60 Z2683 60)⟩,Z3635⟩,⟨⟨(R u65 Z849 65),(R Z5331 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1969,Z6222,Z1969,Z1969⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7268 u110 110),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4362 u27 27),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1172,(R Z5522 u106 106),Z1172,Z1172⟩,⟨Z2225,(R Z6626 u64 64),Z2225,Z2225⟩,⟨(R u60 Z3060 60),(R Z7488 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z328 u79 79),Z4628,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1498,(R Z5755 u106 106),Z1498,Z1498⟩,⟨(R u112 Z2497 112),(R Z6873 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3376,(R Z7768 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z613 15),Z5233,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1818,Z6002,Z1818,Z1818⟩,⟨(R u53 Z2728 53),(R Z7091 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3710⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R (R Z5377 u26 26) u106 106),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u103 Z2024 103),Z6298,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2890,Z7301,Z2890,Z2890⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4414,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5554,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6690 u110 110),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R Z3181 u64 64),(R Z7596 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4680,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5782 u106 106),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2560,Z6915,Z2560,Z2560⟩,⟨Z3493,Z7805,Z3493,Z3493⟩⟩,⟨⟨(R u78 Z690 78),Z5277,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u68 Z1859 68),Z6074,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),(R Z7167 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3741⟩,⟨⟨(R u68 Z1006 68),(R Z5410 u26 26),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2062 103),Z6374,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2916 57),(R (R Z7369 u31 31) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4222⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4500,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1331,Z5582,Z1331,Z1331⟩,⟨(R Z2345 u110 110),Z6745,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3244,(R Z7655 u31 31),Z3244,Z3244⟩⟩,⟨⟨(R u65 Z424 65),Z4715,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),Z5812,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,Z6944,Z2637,Z2637⟩,⟨Z3555,(R Z7837 u110 110),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z720 15),Z5306,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6150,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2780 117),(R Z7198 u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3787⟩,⟨⟨(R u22 Z1077 22),(R Z5446 u27 27),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u121 Z2126 121),Z6470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),Z7427,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4290 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4334 u27 27),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1155 u31 31),(R Z5486 u27 27),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2210,(R Z6578 u31 31),Z2210,Z2210⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7472,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z228,(R Z4588 u106 106),Z228,Z228⟩,⟨Z1447,Z5686,Z1447,Z1447⟩,⟨(R u112 Z2433 112),(R Z6825 u110 110),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3335,(R (R Z7737 u31 31) u110 110),Z3335,Z3335⟩⟩,⟨⟨(R Z541 u79 79),(R Z5214 u27 27),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1773,Z5865,Z1773,Z1773⟩,⟨Z2704,(R Z7031 u110 110),Z2704,Z2704⟩,Z3645⟩,⟨⟨(R u22 Z871 22),(R Z5336 u26 26),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R Z1974 u110 110),Z6234,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2845 117),(R Z7279 u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4367 u27 27),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1182,Z5527,Z1182,Z1182⟩,⟨Z2234,Z6642,Z2234,Z2234⟩,⟨(R (R u60 Z3073 60) u64 64),Z7528,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4632,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1504 32),(R Z5760 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z6882 u64 64),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3415,(R Z7773 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z632 78),Z5252,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u4 Z1828 4),Z6018,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z7110,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3719⟩,⟨⟨Z952,(R Z5382 u26 26),Z952,Z952⟩,⟨(R u103 Z2028 103),(R Z6314 u31 31),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2900,Z7333,Z2900,Z2900⟩,Z3884⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u12 12) u20 20),Z4419,(R (R (R u4 Z158 4) u12 12) u20 20),(R (R (R u4 Z158 4) u12 12) u20 20)⟩,⟨(R u57 Z1253 57),Z5560,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2295,(R (R Z6698 u64 64) u110 110),Z2295,Z2295⟩,⟨Z3202,(R Z7627 u110 110),Z3202,Z3202⟩⟩,⟨⟨(R u68 Z378 68),Z4689,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5790,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2585,(R Z6923 u31 31),Z2585,Z2585⟩,⟨Z3501,Z7810,Z3501,Z3501⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5284,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u68 Z1864 68),Z6090,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),Z7176,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3747⟩,⟨⟨Z1023,(R Z5417 u26 26),Z1023,Z1023⟩,⟨(R u112 Z2070 112),Z6410,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2921 57),Z7385,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4509,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1335 u92 92),(R Z5664 u106 106),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2354,(R Z6763 u64 64),Z2354,Z2354⟩,⟨Z3256,(R (R Z7659 u31 31) u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z431 65),Z4720,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1720,Z5824,Z1720,Z1720⟩,⟨Z2660,Z6972,Z2660,Z2660⟩,⟨Z3591,(R Z7843 u110 110),Z3591,Z3591⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R (R Z5313 u26 26) u27 27),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨Z1926,Z6170,Z1926,Z1926⟩,⟨(R u117 Z2785 117),Z7220,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3806⟩,⟨⟨(R u22 Z1090 22),(R Z5452 u27 27),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2138,Z6481,Z2138,Z2138⟩,⟨(R u121 Z2941 121),Z7431,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4298 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4346 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1160,(R Z5497 u27 27),Z1160,Z1160⟩,⟨Z2216,(R Z6592 u31 31),Z2216,Z2216⟩,⟨(R u57 Z3011 57),(R Z7478 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4600,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1473 u31 31),Z5697,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u103 Z2441 103),Z6845,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3351,(R Z7753 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z577 68),(R Z5221 u27 27),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1789,Z5958,Z1789,Z1789⟩,⟨Z2715,(R Z7036 u64 64),Z2715,Z2715⟩,Z3675⟩,⟨⟨Z905,(R Z5354 u26 26),Z905,Z905⟩,⟨(R u103 Z2007 103),Z6254,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2859,(R Z7286 u64 64),Z2859,Z2859⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4390,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R Z5542 u106 106),(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨Z2238,Z6662,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7541,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4643,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1533,(R Z5766 u106 106),Z1533,Z1533⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6902,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3422,(R (R Z7790 u31 31) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R Z651 u79 79),Z5257,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1836 4),Z6034,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),(R Z7140 u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3729⟩,⟨⟨Z961,(R Z5392 u26 26),Z961,Z961⟩,⟨(R (R Z2051 u39 39) u48 48),Z6330,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨Z2905,Z7340,Z2905,Z2905⟩,(R Z4194 u27 27)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4475 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1268 121),Z5565,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2316,(R Z6708 u64 64),Z2316,Z2316⟩,⟨(R Z3208 u110 110),Z7644,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u1 Z392 1),Z4696,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5795,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2608,(R Z6931 u64 64),Z2608,Z2608⟩,⟨Z3528,(R Z7816 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z706 15),Z5290,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u53 Z1888 53),Z6102,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2756 53),Z7185,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3775⟩,⟨⟨(R u53 Z1038 53),(R Z5423 u27 27),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,(R Z6434 u110 110),Z2083,Z2083⟩,⟨(R u57 Z2928 57),Z7395,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4258 u26 26)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4554 u106 106),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1339,(R Z5670 u106 106),Z1339,Z1339⟩,⟨(R (R Z2371 u14 14) u48 48),Z6787,(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨Z3261,Z7664,Z3261,Z3261⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4732,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1734,Z5830,Z1734,Z1734⟩,⟨Z2665,(R Z6997 u110 110),Z2665,Z2665⟩,⟨Z3596,(R Z7849 u110 110),Z3596,Z3596⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5319 u26 26) u27 27),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1937,Z6186,Z1937,Z1937⟩,⟨(R u53 Z2807 53),Z7235,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3827⟩,⟨⟨(R u22 Z1099 22),(R (R Z5468 u27 27) u106 106),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2154,(R Z6492 u64 64),Z2154,Z2154⟩,⟨(R u121 Z2945 121),Z7450,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4308 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4314 u27 27),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1130,(R Z5475 u27 27),Z1130,Z1130⟩,⟨Z2162,(R Z6554 u110 110),Z2162,Z2162⟩,⟨(R u57 Z2951 57),(R Z7458 u31 31),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4568 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1386,Z5676,Z1386,Z1386⟩,⟨(R u15 Z2414 15),Z6798,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u112 Z3304 112),Z7679,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z493,(R Z5202 u26 26),Z493,Z493⟩,⟨Z1750,Z5853,Z1750,Z1750⟩,⟨(R u60 Z2674 60),(R (R Z7008 u31 31) u64 64),(R u60 Z2674 60),(R u60 Z2674 60)⟩,Z3619⟩,⟨⟨(R u1 Z825 1),(R (R Z5326 u26 26) u27 27),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1954,Z6210,Z1954,Z1954⟩,⟨(R u53 Z2821 53),(R Z7262 u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4354 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1165,(R Z5504 u27 27),Z1165,Z1165⟩,⟨Z2222,(R Z6614 u110 110),Z2222,Z2222⟩,⟨(R u121 Z3039 121),(R (R Z7485 u64 64) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u103 Z311 103),Z4618,(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1495,Z5704,Z1495,Z1495⟩,⟨(R u112 Z2488 112),Z6860,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3359,(R Z7764 u110 110),Z3359,Z3359⟩⟩,⟨⟨Z599,Z5229,Z599,Z599⟩,⟨Z1805,Z5978,Z1805,Z1805⟩,⟨(R u53 Z2724 53),Z7080,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3696⟩,⟨⟨(R Z916 u86 86),(R Z5362 u26 26),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u103 Z2016 103),(R Z6278 u110 110),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2881 u64 64),(R Z7292 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4406,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1218,(R Z5549 u106 106),Z1218,Z1218⟩,⟨(R u60 Z2245 60),Z6678,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3158,(R Z7561 u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z365 68),Z4648,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1592,(R Z5778 u106 106),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6912,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,Z7801,Z3488,Z3488⟩⟩,⟨⟨(R u78 Z684 78),(R Z5273 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u68 Z1853 68),Z6054,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),(R Z7151 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3737⟩,⟨⟨Z969,(R Z5404 u26 26),Z969,Z969⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6350,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨Z2910,(R Z7362 u31 31),Z2910,Z2910⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4490,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1277 121),Z5577,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,Z6734,Z2334,Z2334⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7651 u64 64),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4708,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),Z5807,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6941,Z2623,Z2623⟩,⟨Z3540,(R Z7831 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z714 15),Z5302,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u117 Z1907 117),Z6138,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),(R Z7193 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3783⟩,⟨⟨(R u117 Z1067 117),(R Z5430 u27 27),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2121 121),(R Z6458 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),Z7424,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4280 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4324 u27 27),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1152,(R Z5482 u27 27),Z1152,Z1152⟩,⟨Z2196,(R Z6568 u64 64),Z2196,Z2196⟩,⟨(R u121 Z2979 121),(R Z7464 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4582 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1390 u92 92),Z5682,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u112 (R u103 Z2429 103) 112),(R Z6820 u31 31),(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨Z3323,(R (R Z7684 u64 64) u110 110),Z3323,Z3323⟩⟩,⟨⟨Z529,(R Z5208 u27 27),Z529,Z529⟩,⟨(R Z1763 u106 106),Z5859,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2693,Z7028,Z2693,Z2693⟩,Z3637⟩,⟨⟨(R u65 Z851 65),(R Z5332 u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1971 u110 110),Z6226,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2836 117),Z7270,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4364 u27 27),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1177,Z5523,Z1177,Z1177⟩,⟨Z2228,Z6630,Z2228,Z2228⟩,⟨(R u60 (R u28 Z3061 28) 60),(R Z7503 u31 31),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨Z334,Z4629,Z334,Z334⟩,⟨Z1499,(R Z5756 u106 106),Z1499,Z1499⟩,⟨(R u112 Z2498 112),(R Z6874 u110 110),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3380,(R Z7769 u31 31),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z614 15),Z5234,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u4 Z1822 4),Z6006,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R Z7106 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3712⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R (R Z5378 u26 26) u106 106),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u103 Z2025 103),Z6301,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2894,(R Z7303 u110 110),Z2894,Z2894⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4415,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1233 u96 96),Z5555,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2273 112),(R Z6692 u110 110),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3182 u64 64),(R (R Z7604 u31 31) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4685,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1601 u96 96),(R Z5784 u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2576,(R Z6916 u64 64),Z2576,Z2576⟩,⟨Z3495,(R Z7807 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z692 78),Z5279,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u68 Z1860 68),Z6078,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R (R Z7169 u64 64) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3743⟩,⟨⟨(R u68 Z1008 68),(R Z5411 u26 26),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6382,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u57 Z2917 57),Z7371,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4238⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4505,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1332,Z5583,Z1332,Z1332⟩,⟨(R Z2346 u110 110),Z6756,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3246,(R (R Z7656 u31 31) u110 110),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z427 65),Z4716,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1700 65),Z5813,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,(R Z6945 u64 64),Z2639,Z2639⟩,⟨Z3559,(R (R Z7839 u64 64) u110 110),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z723 15),Z5308,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u117 Z1914 117),(R Z6154 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2781 117),Z7199,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3789⟩,⟨⟨(R u22 Z1082 22),(R Z5448 u27 27),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u121 Z2128 121),Z6474,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),Z7428,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4294 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4337 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1156,(R Z5487 u27 27),Z1156,Z1156⟩,⟨Z2212,(R Z6582 u31 31),Z2212,Z2212⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7473 u64 64),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R Z250 u14 14),Z4590,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1469 u31 31),Z5693,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u112 (R u103 Z2435 103) 112),Z6826,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3337,(R (R Z7740 u31 31) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z544 u79 79),(R Z5217 u27 27),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1779,Z5868,Z1779,Z1779⟩,⟨Z2705,(R (R Z7033 u64 64) u110 110),Z2705,Z2705⟩,Z3649⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5338 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1975 u110 110),Z6238,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7280,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4368 u27 27),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z5528,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨Z2235,Z6646,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7530 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4636,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u22 Z1509 22),(R Z5762 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z6883 u64 64),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3417,(R (R Z7786 u31 31) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z633 78),Z5253,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u4 Z1831 4),Z6022,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R Z7117 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3725⟩,⟨⟨Z954,(R Z5386 u26 26),Z954,Z954⟩,⟨(R u103 Z2029 103),Z6318,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2902,(R Z7334 u31 31),Z2902,Z2902⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4420,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u57 Z1254 57),Z5561,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2297,(R (R Z6700 u64 64) u110 110),Z2297,Z2297⟩,⟨(R Z3205 u110 110),(R Z7631 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u68 Z379 68),Z4690,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5791,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2600,Z6926,Z2600,Z2600⟩,⟨Z3505,(R Z7811 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5286,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1865,Z6094,Z1865,Z1865⟩,⟨Z2753,(R Z7179 u31 31),Z2753,Z2753⟩,Z3749⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),(R Z5419 u27 27),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u112 Z2071 112),Z6418,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2922 57),(R Z7387 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4250⟩⟩,⟨⟨⟨Z175,Z4510,Z175,Z175⟩,⟨(R Z1336 u92 92),(R Z5666 u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2356,Z6781,Z2356,Z2356⟩,⟨Z3258,Z7661,Z3258,Z3258⟩⟩,⟨⟨Z436,Z4729,Z436,Z436⟩,⟨Z1724,Z5826,Z1724,Z1724⟩,⟨Z2661,(R Z6978 u110 110),Z2661,Z2661⟩,⟨Z3593,(R (R Z7845 u64 64) u110 110),Z3593,Z3593⟩⟩,⟨⟨Z758,(R (R Z5315 u26 26) u27 27),Z758,Z758⟩,⟨Z1928,Z6174,Z1928,Z1928⟩,⟨(R u117 Z2787 117),Z7228,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3809⟩,⟨⟨(R u22 Z1093 22),(R Z5453 u27 27),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2147,Z6482,Z2147,Z2147⟩,⟨(R u121 Z2942 121),Z7432,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4299 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4349 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,(R Z5498 u27 27),Z1161,Z1161⟩,⟨Z2217,(R (R Z6598 u31 31) u64 64),Z2217,Z2217⟩,⟨(R u57 Z3013 57),Z7480,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z281,Z4604,Z281,Z281⟩,⟨Z1475,Z5698,Z1475,Z1475⟩,⟨(R u103 Z2444 103),(R Z6847 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3352,(R Z7755 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z581 68),Z5223,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u103 Z1796 103),Z5962,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2716 u124 124),Z7053,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3677⟩,⟨⟨(R Z911 u86 86),(R Z5357 u26 26),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u103 Z2008 103),(R Z6258 u31 31),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2865,(R Z7287 u110 110),Z2865,Z2865⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4401,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 (R u22 Z1197 22) 32),(R Z5543 u106 106),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2239,Z6666,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7542 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4644,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u78 Z1536 78),(R Z5767 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6905,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,(R (R Z7791 u31 31) u110 110),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z679 78),(R Z5268 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u4 Z1837 4),Z6038,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R (R Z7141 u31 31) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3730⟩,⟨⟨Z964,(R Z5393 u26 26),Z964,Z964⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z6334 u110 110),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z2906,(R Z7342 u64 64),Z2906,Z2906⟩,(R Z4196 u27 27)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4476 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1270 121),Z5572,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2318,(R Z6709 u64 64),Z2318,Z2318⟩,⟨(R Z3209 u110 110),Z7647,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u1 Z395 1),Z4704,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5802,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2609,Z6934,Z2609,Z2609⟩,⟨Z3531,(R Z7817 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z707 15),Z5291,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u53 Z1891 53),Z6110,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 (R u22 Z2757 22) 53),Z7186,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,Z3776⟩,⟨⟨(R u53 Z1039 53),(R Z5425 u27 27),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u57 Z2086 57),Z6442,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),(R Z7396 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4266 u26 26)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4556 u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1340 u92 92),(R Z5671 u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z6789 u110 110),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3263,(R Z7666 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),(R (R Z5193 u26 26) u27 27),(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨Z1735,Z5831,Z1735,Z1735⟩,⟨Z2666,Z6998,Z2666,Z2666⟩,⟨Z3613,(R (R Z7850 u64 64) u110 110),Z3613,Z3613⟩⟩,⟨⟨Z811,(R (R Z5321 u26 26) u27 27),Z811,Z811⟩,⟨Z1939,Z6194,Z1939,Z1939⟩,⟨(R u53 Z2808 53),(R Z7237 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3828⟩,⟨⟨(R u22 Z1100 22),(R (R Z5469 u27 27) u106 106),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2157,(R Z6534 u31 31),Z2157,Z2157⟩,⟨Z2946,(R Z7452 u64 64),Z2946,Z2946⟩,(R Z4309 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4315 u27 27),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1135,(R Z5477 u27 27),Z1135,Z1135⟩,⟨Z2189,Z6558,Z2189,Z2189⟩,⟨(R u57 Z2952 57),(R Z7459 u31 31),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4572 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1387,Z5678,Z1387,Z1387⟩,⟨(R u15 Z2417 15),(R Z6802 u110 110),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7681 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z506 15),(R Z5204 u26 26),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1760 u106 106),Z5855,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2677 60),(R Z7015 u64 64),(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3620⟩,⟨⟨(R u1 Z828 1),(R Z5328 u26 26),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1963,Z6214,Z1963,Z1963⟩,⟨(R u117 Z2833 117),(R (R Z7264 u31 31) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4355 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1166,(R Z5505 u27 27),Z1166,Z1166⟩,⟨Z2223,Z6618,Z2223,Z2223⟩,⟨(R u121 Z3040 121),Z7486,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u103 Z317 103),Z4619,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1496,Z5707,Z1496,Z1496⟩,⟨(R u112 Z2489 112),(R Z6862 u64 64),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3373,(R (R Z7765 u64 64) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z611 15),Z5230,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u103 Z1808 103),Z5982,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2725 53),(R Z7081 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3707⟩,⟨⟨Z917,(R (R Z5374 u26 26) u106 106),Z917,Z917⟩,⟨(R u103 Z2018 103),Z6286,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R Z2883 u64 64),Z7295,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4408,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5550 u106 106),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u60 Z2250 60),Z6682,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3179 u64 64),Z7575,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4674,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1594,(R Z5779 u106 106),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6913 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R Z7802 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z686 78),(R Z5275 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u68 Z1854 68),Z6062,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R Z7162 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3738⟩,⟨⟨(R u68 Z999 68),(R Z5407 u26 26),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2059 103),Z6362,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2911,(R (R Z7366 u31 31) u110 110),Z2911,Z2911⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4491,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),Z5579,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2342 u110 110),Z6740,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7652 u31 31),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4713,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),Z5809,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z6942 u110 110),Z2634,Z2634⟩,⟨Z3543,(R Z7832 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z716 15),Z5303,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6142,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 (R u22 Z2762 22) 53),Z7196,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,Z3784⟩,⟨⟨(R u117 Z1069 117),(R (R Z5444 u27 27) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),Z6462,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),(R Z7425 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4282 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4330 u27 27) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1153 u31 31),(R Z5483 u27 27),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2198,(R Z6570 u31 31),Z2198,Z2198⟩,⟨(R u121 Z2981 121),Z7466,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4584 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1391 u92 92),Z5683,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u112 Z2430 112),Z6821,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3325,(R Z7686 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z535,(R (R Z5212 u27 27) u106 106),Z535,Z535⟩,⟨(R Z1764 u106 106),Z5862,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2698,Z7029,Z2698,Z2698⟩,Z3641⟩,⟨⟨Z859,(R Z5334 u26 26),Z859,Z859⟩,⟨(R Z1972 u110 110),(R Z6230 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2843 117),(R Z7271 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4365 u27 27),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1178,Z5524,Z1178,Z1178⟩,⟨Z2230,Z6634,Z2230,Z2230⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z7511 u64 64),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨(R u4 Z335 4),Z4630,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1500,(R Z5757 u106 106),Z1500,Z1500⟩,⟨(R u112 Z2499 112),(R Z6878 u110 110),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3412,(R Z7771 u31 31),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z615 15),(R Z5248 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1825 4),Z6010,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),Z7108,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3713⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R (R Z5380 u26 26) u106 106),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u103 Z2026 103),Z6302,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2896,Z7304,Z2896,Z2896⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4416,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5557,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u112 Z2275 112),(R Z6694 u110 110),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3183,(R Z7622 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u68 Z373 68),Z4686,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5785 u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2581,Z6917,Z2581,Z2581⟩,⟨Z3498,(R Z7808 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z695 78),Z5281,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u68 Z1862 68),Z6082,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),(R Z7172 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3745⟩,⟨⟨(R u68 Z1012 68),(R Z5413 u26 26),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z6386 u110 110),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u57 Z2918 57),(R Z7376 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4240⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4507,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1333,Z5586,Z1333,Z1333⟩,⟨Z2347,Z6758,Z2347,Z2347⟩,⟨Z3247,(R Z7657 u31 31),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z428 65),Z4718,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1712,Z5816,Z1712,Z1712⟩,⟨Z2649,(R Z6958 u64 64),Z2649,Z2649⟩,⟨Z3560,(R Z7841 u64 64),Z3560,Z3560⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z5309,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u117 Z1917 117),Z6158,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2782 117),Z7200,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3801⟩,⟨⟨(R u22 Z1087 22),(R Z5449 u27 27),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R Z2131 u106 106),(R Z6477 u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2938 121),Z7429,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4296 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4338 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1157,(R Z5494 u27 27),Z1157,Z1157⟩,⟨Z2213,(R (R Z6586 u31 31) u110 110),Z2213,Z2213⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7475 u110 110),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u78 Z263 78),Z4592,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1470 u31 31),Z5694,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u103 Z2438 103),(R Z6828 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3339,(R Z7744 u110 110),Z3339,Z3339⟩⟩,⟨⟨(R Z545 u79 79),(R Z5218 u27 27),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1787 u39 39),Z5871,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2713 u124 124),Z7034,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3671⟩,⟨⟨Z892,(R Z5339 u26 26),Z892,Z892⟩,⟨(R Z1976 u110 110),Z6245,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2847 117),(R Z7282 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4382 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1186 22),Z5530,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2236,Z6654,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7538 u31 31) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4641,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 (R u22 Z1515 22) 32),(R Z5763 u106 106),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z6900 u64 64),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3418,(R (R Z7787 u31 31) u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z634 78),Z5254,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u4 Z1833 4),(R Z6026 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z7136 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3726⟩,⟨⟨Z956,(R Z5389 u26 26),Z956,Z956⟩,⟨Z2030,Z6322,Z2030,Z2030⟩,⟨Z2903,Z7337,Z2903,Z2903⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4473 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1256 u26 26) u27 27),Z5562,(R (R Z1256 u26 26) u27 27),(R (R Z1256 u26 26) u27 27)⟩,⟨Z2299,Z6702,Z2299,Z2299⟩,⟨Z3206,(R Z7632 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z387,Z4691,Z387,Z387⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5792,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2602,(R Z6928 u110 110),Z2602,Z2602⟩,⟨Z3506,(R Z7812 u110 110),Z3506,Z3506⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5287,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1871,(R Z6098 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2754 53),Z7182,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3756⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),(R (R Z5421 u27 27) u106 106),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R u112 Z2073 112),Z6422,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2926 57),(R Z7392 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4511,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1337 u92 92),(R Z5667 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2365,Z6783,Z2365,Z2365⟩,⟨Z3259,Z7662,Z3259,Z3259⟩⟩,⟨⟨Z440,Z4730,Z440,Z440⟩,⟨Z1726,Z5827,Z1726,Z1726⟩,⟨Z2662,Z6979,Z2662,Z2662⟩,⟨Z3594,(R Z7847 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5317 u26 26) u27 27) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1933,Z6178,Z1933,Z1933⟩,⟨(R Z2805 u86 86),(R Z7229 u31 31),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3823⟩,⟨⟨(R u22 Z1097 22),(R (R Z5465 u27 27) u106 106),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2149,Z6486,Z2149,Z2149⟩,⟨(R u121 Z2943 121),(R Z7433 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4300 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4350 u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1162,(R Z5499 u27 27),Z1162,Z1162⟩,⟨Z2219,Z6602,Z2219,Z2219⟩,⟨(R u121 Z3036 121),(R Z7482 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z289 15),Z4608,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1476,Z5700,Z1476,Z1476⟩,⟨(R u112 Z2485 112),(R Z6848 u31 31),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3353,(R Z7758 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z583 68),(R Z5225 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u103 Z1797 103),Z5966,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2717 u124 124),(R Z7059 u31 31),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3690⟩,⟨⟨(R Z913 u86 86),(R Z5358 u26 26),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u103 Z2010 103),Z6262,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2869,(R (R Z7289 u64 64) u110 110),Z2869,Z2869⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4402,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u22 Z1198 22),(R Z5545 u106 106),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2240,(R Z6670 u64 64),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7543,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4645,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u78 Z1545 78),(R Z5774 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6907,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3460,(R (R (R Z7793 u31 31) u64 64) u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u78 Z680 78),(R Z5269 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1838 4),Z6042,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z7142 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3732⟩,⟨⟨Z966,(R Z5395 u26 26),Z966,Z966⟩,⟨(R Z2053 u39 39),Z6338,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2907,(R Z7353 u31 31),Z2907,Z2907⟩,Z4198⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4478,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1271 121),Z5573,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2319,(R Z6710 u64 64),Z2319,Z2319⟩,⟨Z3211,(R Z7648 u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),Z4705,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1659,Z5803,Z1659,Z1659⟩,⟨Z2610,Z6936,Z2610,Z2610⟩,⟨Z3534,(R Z7822 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z709 15),Z5298,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6114,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2758 53),(R Z7187 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3778⟩,⟨⟨(R u117 Z1062 117),(R Z5426 u27 27),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2089 57),(R Z6446 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2930 121),(R Z7397 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4274 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4560 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1379,Z5672,Z1379,Z1379⟩,⟨(R (R Z2374 u14 14) u48 48),Z6791,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3292,(R Z7672 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u78 Z472 78),(R Z5194 u26 26),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1736,Z5833,Z1736,Z1736⟩,⟨Z2667,(R Z7000 u64 64),Z2667,Z2667⟩,⟨Z3614,(R (R Z7851 u64 64) u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5322 u26 26) u27 27),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1942,(R Z6198 u31 31),Z1942,Z1942⟩,⟨(R u53 Z2810 53),Z7254,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3829⟩,⟨⟨(R u22 Z1101 22),(R (R Z5471 u27 27) u106 106),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2159,Z6538,Z2159,Z2159⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7455 u31 31),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,(R Z4310 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4316 u27 27),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1150 u31 31),(R Z5479 u27 27),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2191,Z6562,Z2191,Z2191⟩,⟨(R u57 Z2954 57),(R (R Z7460 u31 31) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4574 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1388 u92 92),Z5679,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u15 Z2420 15),(R Z6805 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3317,(R Z7682 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z5206 u26 26),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1761,Z5856,Z1761,Z1761⟩,⟨(R u60 Z2680 60),(R Z7021 u64 64),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3633⟩,⟨⟨(R u65 Z840 65),(R (R Z5330 u26 26) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1966,(R Z6218 u110 110),Z1966,Z1966⟩,⟨(R u117 Z2834 117),Z7266,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4356 u27 27),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1169,(R Z5508 u27 27),Z1169,Z1169⟩,⟨Z2224,Z6622,Z2224,Z2224⟩,⟨(R u121 Z3041 121),(R Z7487 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u103 Z323 103),Z4620,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1497,(R Z5753 u106 106),Z1497,Z1497⟩,⟨(R u112 Z2490 112),Z6871,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3375,(R Z7767 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z612 15),Z5231,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1815,Z5998,Z1815,Z1815⟩,⟨(R u53 Z2726 53),Z7087,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3708⟩,⟨⟨Z930,(R (R Z5376 u26 26) u106 106),Z930,Z930⟩,⟨(R u103 Z2021 103),Z6294,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2885 u64 64),(R Z7298 u31 31),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4413,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1230 u86 86) u96 96),Z5551,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u60 Z2256 60),(R Z6686 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3180 u64 64),(R Z7577 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4676,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1597,(R Z5781 u106 106),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6914,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,Z7803,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z689 78),(R Z5276 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u68 Z1857 68),Z6070,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),(R Z7166 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3739⟩,⟨⟨(R u68 Z1002 68),(R Z5408 u26 26),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6370,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u57 Z2914 57),(R Z7367 u31 31),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4496,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1280 121),Z5580,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2344 u110 110),Z6743,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3237 u31 31),(R Z7654 u31 31),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u65 Z422 65),Z4714,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),Z5810,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z6943,Z2635,Z2635⟩,⟨Z3553,(R Z7833 u110 110),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z718 15),Z5305,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6146,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 (R u22 Z2763 22) 53),Z7197,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,Z3786⟩,⟨⟨(R Z1070 u86 86),(R Z5445 u27 27),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2125 121),Z6466,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),Z7426,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4284 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4332 u27 27) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1154 u31 31),(R Z5484 u27 27),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2207,(R Z6574 u31 31),Z2207,Z2207⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7467 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z225,(R Z4586 u106 106),Z225,Z225⟩,⟨(R Z1392 u92 92),Z5685,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6823,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨Z3331,(R Z7687 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z540 u79 79),(R Z5213 u27 27),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨Z2699,(R Z7030 u64 64),Z2699,Z2699⟩,Z3642⟩,⟨⟨Z864,(R Z5335 u26 26),Z864,Z864⟩,⟨Z1973,(R Z6232 u64 64),Z1973,Z1973⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7277 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4366 u27 27),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1181,Z5526,Z1181,Z1181⟩,⟨Z2233,(R Z6638 u110 110),Z2233,Z2233⟩,⟨(R u60 (R u28 Z3072 28) 60),(R Z7522 u31 31),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨(R u4 Z339 4),Z4631,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 (R u22 Z1502 22) 32),(R Z5759 u106 106),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u112 Z2500 112),(R (R Z6880 u64 64) u110 110),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3413,(R (R Z7772 u31 31) u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z631 78),Z5249,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u4 Z1827 4),(R Z6014 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R Z7109 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3716⟩,⟨⟨Z948,(R (R Z5381 u26 26) u106 106),Z948,Z948⟩,⟨(R u103 Z2027 103),Z6310,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2899,(R Z7306 u64 64),Z2899,Z2899⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4418,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1235,Z5558,Z1235,Z1235⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6697 u64 64) u110 110),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3199,(R Z7626 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z377 68),Z4688,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5788 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2582,Z6920,Z2582,Z2582⟩,⟨Z3500,Z7809,Z3500,Z3500⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5283,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u68 Z1863 68),(R Z6086 u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),Z7173,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3746⟩,⟨⟨(R u68 Z1015 68),(R Z5414 u26 26),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u112 Z2067 112),(R Z6398 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2920 57),Z7377,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4246⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4508,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1334,(R Z5663 u106 106),Z1334,Z1334⟩,⟨Z2353,(R Z6760 u110 110),Z2353,Z2353⟩,⟨Z3255,(R Z7658 u31 31),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z430 65),Z4719,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1717,Z5823,Z1717,Z1717⟩,⟨Z2659,(R Z6970 u64 64),Z2659,Z2659⟩,⟨Z3589,(R Z7842 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z5312,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨Z1924,Z6162,Z1924,Z1924⟩,⟨(R u117 Z2784 117),(R Z7201 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3803⟩,⟨⟨(R u22 Z1088 22),(R Z5450 u27 27),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2137,(R Z6478 u110 110),Z2137,Z2137⟩,⟨(R u121 Z2939 121),(R Z7430 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4297 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4339 u27 27),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,(R Z5495 u27 27),Z1158,Z1158⟩,⟨Z2215,(R Z6590 u31 31),Z2215,Z2215⟩,⟨(R u57 Z3010 57),Z7477,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4599,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1471 u31 31),Z5696,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2439,(R Z6839 u31 31),Z2439,Z2439⟩,⟨Z3341,(R Z7747 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z574 68),(R Z5220 u27 27),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1788 u39 39),Z5954,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2714 u124 124),(R Z7035 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3674⟩,⟨⟨Z899,(R (R Z5353 u26 26) u106 106),Z899,Z899⟩,⟨(R u103 Z2005 103),Z6246,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7284,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4386,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1191 32),Z5531,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2237,(R Z6658 u110 110),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7540,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4642,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u78 Z1532 78),(R Z5764 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6901,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3420,(R Z7788 u31 31),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z635 78),Z5256,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u4 Z1834 4),Z6030,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R Z7137 u31 31),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3727⟩,⟨⟨Z958,(R Z5391 u26 26),Z958,Z958⟩,⟨Z2046,Z6326,Z2046,Z2046⟩,⟨Z2904,(R Z7339 u110 110),Z2904,Z2904⟩,(R Z4190 u26 26)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4474 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1265 121),Z5564,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2304,(R Z6706 u64 64),Z2304,Z2304⟩,⟨(R Z3207 u110 110),(R Z7643 u31 31),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u1 Z389 1),Z4692,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1620 32),Z5794,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2607,Z6929,Z2607,Z2607⟩,⟨Z3527,(R (R Z7814 u64 64) u110 110),Z3527,Z3527⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5288,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u53 Z1879 53),(R Z6100 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),(R Z7184 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3763⟩,⟨⟨(R u53 Z1036 53),(R Z5422 u27 27),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u112 Z2076 112),Z6430,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2927 57),(R (R Z7394 u64 64) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4254 u26 26) u27 27)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4512,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1338 u92 92),(R Z5668 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6785,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3260,(R Z7663 u110 110),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),Z4731,(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨Z1729,Z5828,Z1729,Z1729⟩,⟨Z2663,(R Z6981 u64 64),Z2663,Z2663⟩,⟨Z3595,(R Z7848 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z5318 u26 26) u27 27),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1935,Z6182,Z1935,Z1935⟩,⟨Z2806,(R Z7234 u110 110),Z2806,Z2806⟩,Z3826⟩,⟨⟨(R u22 Z1098 22),(R (R Z5467 u27 27) u106 106),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2151,(R Z6490 u64 64),Z2151,Z2151⟩,⟨(R u121 Z2944 121),(R Z7444 u31 31),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4306 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4351 u27 27),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1163,(R Z5501 u27 27),Z1163,Z1163⟩,⟨Z2220,Z6606,Z2220,Z2220⟩,⟨(R u121 Z3037 121),(R Z7483 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z295 15),Z4614,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1485,Z5701,Z1485,Z1485⟩,⟨(R u112 Z2486 112),(R (R Z6855 u31 31) u64 64),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3355,(R Z7762 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z587 68),Z5226,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u103 Z1802 103),Z5970,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2718 u124 124),Z7070,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3691⟩,⟨⟨Z914,(R Z5359 u26 26),Z914,Z914⟩,⟨(R u103 Z2012 103),Z6270,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2878,Z7290,Z2878,Z2878⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4403,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1202 32),(R Z5546 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2241,(R Z6672 u64 64),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7553 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4646,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5775 u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6908 u31 31),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3465,(R (R Z7795 u31 31) u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u78 Z681 78),(R Z5271 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u68 Z1848 68),Z6046,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),(R (R Z7144 u31 31) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3733⟩,⟨⟨Z967,(R Z5396 u26 26),Z967,Z967⟩,⟨(R (R Z2055 u39 39) u48 48),Z6342,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨Z2908,(R Z7358 u110 110),Z2908,Z2908⟩,Z4199⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4480,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1274 121),Z5575,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2320,(R Z6712 u64 64),Z2320,Z2320⟩,⟨(R Z3232 u64 64),Z7649,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4706,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1663 1),Z5805,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6937 u31 31),Z2611,Z2611⟩,⟨Z3536,(R Z7827 u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z710 15),Z5299,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u117 Z1903 117),Z6118,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2759 53),Z7190,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3780⟩,⟨⟨(R u117 Z1064 117),(R Z5427 u27 27),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2095 57),Z6453,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),Z7399,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4275 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4566 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1381,Z5674,Z1381,Z1381⟩,⟨Z2401,(R Z6792 u64 64),Z2401,Z2401⟩,⟨(R u112 Z3293 112),(R Z7674 u110 110),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u78 Z478 78),(R Z5196 u26 26),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1738,Z5834,Z1738,Z1738⟩,⟨(R u60 Z2668 60),(R (R Z7005 u31 31) u110 110),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3615,(R Z7852 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5323 u26 26) u27 27),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1945,Z6202,Z1945,Z1945⟩,⟨(R u53 Z2817 53),(R Z7256 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3830⟩,⟨⟨(R u22 Z1102 22),(R (R Z5472 u27 27) u106 106),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2160,Z6546,Z2160,Z2160⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7456 u31 31),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩,(R Z4311 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34669 ok34669)
