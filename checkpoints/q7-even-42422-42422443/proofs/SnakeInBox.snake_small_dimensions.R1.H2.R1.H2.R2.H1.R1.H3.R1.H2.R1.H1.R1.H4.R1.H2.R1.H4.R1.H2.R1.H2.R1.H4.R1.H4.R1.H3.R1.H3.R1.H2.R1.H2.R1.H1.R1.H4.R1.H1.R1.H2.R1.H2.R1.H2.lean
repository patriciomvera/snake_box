import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s27345 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391859) (lf 90119) (lf 90119)) (node (lf 12416589993) (lf 139652607492186) (lf 12416589993) (lf 12416589993)) (node (lf 13893198019) (lf 140752723574840) (lf 13893198019) (lf 13893198019)) (lf 16175177937)) (node (node (lf 10403029131) (lf 17046683655) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 837769591349788726) (lf 7583703081) (lf 7583703081)) (node (lf 14698569923) (lf 6789140490831622602772) (lf 14698569923) (lf 14698569923)) (lf 2105591)) (node (node (lf 810731505810817156) (lf 119852807847943) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669463) (lf 9372026966613175435342) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107619407) (lf 1153040263674527792) (lf 6107619407) (lf 6107619407)) (lf 3227913)) (node (node (lf 14832279693) (lf 138550008840236) (lf 14832279693) (lf 14832279693)) (node (lf 4228259873) (lf 1022407285433204758) (lf 4228259873) (lf 4228259873)) (lf 892971) (lf 3350935))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 810742496027377708) (lf 12550758539) (lf 12550758539)) (node (lf 7449747535) (lf 1022431477776384068) (lf 7449747535) (lf 7449747535)) (lf 811059)) (node (node (lf 1215980696489771014) (lf 1135001673158066220) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3691405347) (lf 9371954895824997842998) (lf 3691405347) (lf 3691405347)) (node (lf 5839151127) (lf 1153035864151556122) (lf 5839151127) (lf 5839151127)) (lf 1007707)) (node (node (lf 2214797335) (lf 1026938371845161046) (lf 2214797335) (lf 2214797335)) (node (lf 3825639465) (lf 9372026973210245202010) (lf 3825639465) (lf 3825639465)) (node (lf 141302345474209) (lf 140750240579646) (lf 141302345474209) (lf 141302345474209)) (lf 3227925)) (node (node (lf 2617548835) (lf 113261912113206) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 140752723329050) (lf 1613893) (lf 1613893)) (lf 1958059) (lf 3457357))) (node (node (node (lf 581639) (lf 12483338298) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 9371981911925203976236) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 17181728988) (lf 53331750412365) (lf 53331750412365)) (lf 1859763)) (node (node (lf 9731956877) (lf 1080962875541815348) (lf 9731956877) (lf 9731956877)) (node (lf 11363716797751741530132) (lf 8855464078357723643962) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108003719927611542) (lf 990906277968871456) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445872513900345131196)) (node (node (lf 12416458905) (lf 1135030260460388448) (lf 12416458905) (lf 12416458905)) (node (lf 11585104749883086422042) (lf 1022407284762116108) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892579) (lf 140752253927494) (lf 1892579) (lf 1892579)) (lf 3244321)) (node (node (lf 99517413531813) (lf 131953878499386) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486189767) (lf 1022413883442593828) (lf 127007486189767) (lf 127007486189767)) (lf 8389500973) (lf 3277145))) (node (node (node (lf 1253509) (lf 15033475168) (lf 1253509) (lf 1253509)) (node (lf 16040583345) (lf 8043744285419708792884) (lf 16040583345) (lf 16040583345)) (node (lf 132506252353681) (lf 1153009475066789902) (lf 132506252353681) (lf 132506252353681)) (lf 8523800679)) (node (node (lf 10134659219) (lf 1135007170716205110) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 1144037459110920268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126020867820241098) (lf 1153029267752779812) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 17249067249)) (node (node (lf 10805797005) (lf 1135039056419192944) (lf 10805797005) (lf 10805797005)) (node (lf 139100905971885) (lf 1022425976594284558) (lf 139100905971885) (lf 139100905971885)) (lf 9076870067985174806694) (lf 3522861)) (node (node (lf 15503646887) (lf 126457662455886) (lf 15503646887) (lf 15503646887)) (node (lf 14027399367) (lf 1022418282294476848) (lf 14027399367) (lf 14027399367)) (lf 16175194319) (lf 3457381)))) (node (node (node (node (lf 548899) (lf 3539315) (lf 548899) (lf 548899)) (node (lf 3020251171) (lf 138553498501216) (lf 3020251171) (lf 3020251171)) (node (lf 14698504331) (lf 124807858847814) (lf 14698504331) (lf 14698504331)) (lf 17248952497)) (node (node (lf 13624270987) (lf 819749699241558060) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 9297996782744185028662) (lf 11879686289) (lf 11879686289)) (node (lf 5570600981) (lf 936852086518841364) (lf 5570600981) (lf 5570600981)) (lf 17248985273)) (node (node (lf 84023517546404981246148614) (lf 131950321729612) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 9371927891819419615318) (lf 135802505322647) (lf 135802505322647)) (node (lf 1576329145255379022) (lf 140750106329144) (lf 1576329145255379022) (lf 1576329145255379022)) (lf 3178765)) (node (node (lf 990879889287708812) (lf 12080218164) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 175926021586976) (lf 124807187447830) (lf 175926021586976) (lf 175926021586976)) (lf 811051) (lf 3522881))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786292772) (lf 9371783753541599313964) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912858300615) (lf 140754334285892) (lf 114912858300615) (lf 114912858300615)) (lf 2056437)) (node (node (lf 927820697673220230) (lf 819754097153851444) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550840499) (lf 9372080996614564446262) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 990888685782564896) (lf 119311441748167) (lf 119311441748167)) (lf 2056411)) (node (node (lf 3825410069) (lf 1144031962157006934) (lf 3825410069) (lf 3825410069)) (node (lf 12416639157) (lf 9371972933313251541088) (lf 12416639157) (lf 12416639157)) (node (lf 141302345375905) (lf 120960239239248) (lf 141302345375905) (lf 141302345375905)) (lf 3162391)) (node (node (lf 12013854883) (lf 125356540198966) (lf 12013854883) (lf 12013854883)) (node (lf 6778593349) (lf 1022413883174158368) (lf 6778593349) (lf 6778593349)) (lf 2056363) (lf 3211601))) (node (node (node (lf 1630343) (lf 1089612) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 8412535051706494795828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418185) (lf 7674512144379207122956) (lf 62127843418185) (lf 62127843418185)) (lf 8389566565)) (node (node (lf 10805715085) (lf 1144013270459334708) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 9372080998813587701818) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691792317210438467608) (lf 846773497975144484) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089087)) (node (node (lf 1269787) (lf 1144037459715145824) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 1022424876948422668) (lf 103916399648923) (lf 103916399648923)) (lf 13134604257418382426180) (lf 3195173)) (node (node (lf 8412526037914533249156) (lf 14362001484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 1022424878559035428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175177901) (lf 3440987))) (node (node (node (lf 1384593) (lf 15435874311) (lf 1384593) (lf 1384593)) (node (lf 12819161231) (lf 8265123228703135580212) (lf 12819161231) (lf 12819161231)) (node (lf 1080987069898670224) (lf 1153022669206519822) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 7986798647)) (node (node (lf 10403111059) (lf 1026922978548154426) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 8412679181188222074958) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020317460381850) (lf 140750106181670) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 17249050849)) (node (node (lf 12684845205) (lf 1144052852877934716) (lf 12684845205) (lf 12684845205)) (node (lf 1564735) (lf 1022405086275698708) (lf 1564735) (lf 1564735)) (lf 16175128745) (lf 3473717)) (node (node (lf 3288670247) (lf 119861129461846) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 1022435874480783408) (lf 14564270277) (lf 14564270277)) (lf 1958119) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 1417387) (lf 138553766936676) (lf 1417387) (lf 1417387)) (node (lf 12249124497688531386436) (lf 17181728956) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 974965)) (node (node (lf 1155085) (lf 927836090164428844) (lf 1155085) (lf 1155085)) (node (lf 132503030833321) (lf 1144014369366573110) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531287650886631444) (lf 140752253517844) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 2105561)) (node (node (lf 118209782145171) (lf 963883579015348302) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 8486511200076538052698) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510223393) (lf 7969930289725995352120) (lf 6510223393) (lf 6510223393)) (lf 3326221)) (node (node (lf 990895282853150860) (lf 123157382692916) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 97322144410151951708749891) (lf 1022435872735952918) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1958125) (lf 3342661))) (node (node (node (lf 565253) (lf 11543814188) (lf 565253) (lf 565253)) (node (lf 103915728511147) (lf 1144008871808434220) (lf 103915728511147) (lf 103915728511147)) (node (lf 113813078204559) (lf 140754334302278) (lf 113813078204559) (lf 113813078204559)) (lf 2056439)) (node (node (lf 3288473615) (lf 927840488345157684) (lf 3288473615) (lf 3288473615)) (node (lf 12282388643) (lf 9371873833230728282170) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 7969822190140798730272) (lf 135804250415255) (lf 135804250415255)) (lf 1711436586065756268)) (node (node (lf 5973155865) (lf 1035947769988956250) (lf 5973155865) (lf 5973155865)) (node (lf 12416622745) (lf 9372081019704308629600) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214430625952) (lf 17181671612) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3326231)) (node (node (lf 55528894341157) (lf 139650191573046) (lf 55528894341157) (lf 55528894341157)) (node (lf 109964384813188) (lf 1022424878290599968) (lf 109964384813188) (lf 109964384813188)) (lf 7584194661) (lf 3375445))) (node (node (node (lf 598033) (lf 13825531982) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 9371783757939645825076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 990896381021896716) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7852564533)) (node (node (lf 14027071633) (lf 927841587856785462) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 1008926169741606988) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384921) (lf 1153018272636338212) (lf 14564384921) (lf 14564384921)) (lf 141304358887615)) (node (node (lf 1270064574753816586) (lf 1135032459349426276) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227823600260169882) (lf 124809334849548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15369543845) (lf 3162407)) (node (node (lf 56628540153895) (lf 15435874380) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 140752723410980) (lf 1646665) (lf 1646665)) (lf 1135039063399366828) (lf 3244383))) (node (node (node (lf 1646761) (lf 16107044871) (lf 1646761) (lf 1646761)) (node (lf 1071953479747289230) (lf 8486511179185817124916) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 712787) (lf 990900779202691086) (lf 712787) (lf 712787)) (lf 2023639)) (node (node (lf 14161240211) (lf 1135009369739460666) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 8855419053356566134862) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386013) (lf 855787295105073200) (lf 16980386013) (lf 16980386013)) (lf 3227907)) (node (node (lf 14832607387) (lf 11543347244) (lf 14832607387) (lf 14832607387)) (node (lf 69823216705591) (lf 1022421578950361108) (lf 69823216705591) (lf 69823216705591)) (lf 1876169) (lf 3178809)) (node (node (lf 3825606697) (lf 131955757547606) (lf 3825606697) (lf 3825606697)) (node (lf 1777865) (lf 140749300523056) (lf 1777865) (lf 1777865)) (lf 1974385) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 139653412798566) (lf 1400995) (lf 1400995)) (node (lf 12249124497688531337228) (lf 140750239850558) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 974947)) (node (node (lf 95117487743115) (lf 1026915281966759980) (lf 95117487743115) (lf 95117487743115)) (node (lf 3691421747) (lf 8265123229802647207990) (lf 3691421747) (lf 3691421747)) (node (lf 5973401671) (lf 1153035863883120662) (lf 5973401671) (lf 5973401671)) (lf 1153056760913395896)) (node (node (lf 963870386017198214) (lf 1080977169192976462) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1515577) (lf 8486529214475047567450) (lf 1515577) (lf 1515577)) (node (lf 141302345474265) (lf 140752253812792) (lf 141302345474265) (lf 141302345474265)) (lf 3260687)) (node (node (lf 1297089471455625232) (lf 138550545711156) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624729795) (lf 1022424877887946778) (lf 13624729795) (lf 13624729795)) (lf 1941675) (lf 3342663))) (node (node (node (lf 1613957) (lf 12080701492) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 8486484153190006341676) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656526) (lf 140754334384208) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2056419)) (node (node (lf 5435957261) (lf 1026919680013271092) (lf 5435957261) (lf 5435957261)) (node (lf 6863008549520194945170) (lf 9371927876426256826426) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972895731106496662) (lf 120958896832544) (lf 972895731106496662) (lf 972895731106496662)) (lf 208915598835820)) (node (node (lf 14563877015) (lf 1144034161046044762) (lf 14563877015) (lf 14563877015)) (node (lf 32439015923739) (lf 1022395190134030348) (lf 32439015923739) (lf 32439015923739)) (node (lf 827491) (lf 1153035866970128452) (lf 827491) (lf 827491)) (lf 3277083)) (node (node (lf 99517145063587) (lf 119859250413626) (lf 99517145063587) (lf 99517145063587)) (node (lf 125357748953220) (lf 124809335013408) (lf 125357748953220) (lf 125357748953220)) (lf 8389501029) (lf 3424599))) (node (node (node (lf 1253511) (lf 14630469637) (lf 1253511) (lf 1253511)) (node (lf 12819243175) (lf 1144013269854945332) (lf 12819243175) (lf 12819243175)) (node (lf 132506252353743) (lf 1153002877996924942) (lf 132506252353743) (lf 132506252353743)) (lf 2007221)) (node (node (lf 1543675923) (lf 1035927978779656246) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1026943867054456908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 936852087592583204) (lf 1794139) (lf 1794139)) (lf 1153061709118554302)) (node (node (lf 14698111115) (lf 1135033558861054054) (lf 14698111115) (lf 14698111115)) (node (lf 12685107373) (lf 1022405085873045518) (lf 12685107373) (lf 12685107373)) (lf 13208400242012121219110) (lf 3375405)) (node (node (lf 12282306727) (lf 117661569302606) (lf 12282306727) (lf 12282306727)) (node (lf 5436416069) (lf 1022425978204897318) (lf 5436416069) (lf 5436416069)) (lf 8523735143) (lf 3514795))) (node (node (node (lf 1812062219) (lf 16912449543) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 9371972909123995729972) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1153040261392826382) (lf 6107619411) (lf 6107619411)) (lf 17114783927)) (node (node (lf 3556974613) (lf 113258623778892) (lf 3556974613) (lf 3556974613)) (node (lf 105015777091751) (lf 9298167932724164952142) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523620443) (lf 7674728336952530599984) (lf 8523620443) (lf 8523620443)) (lf 3547567)) (node (node (lf 12684894349) (lf 123156845821996) (lf 12684894349) (lf 12684894349)) (node (lf 17114325175) (lf 124809334915092) (lf 17114325175) (lf 17114325175)) (lf 1080990369708572840) (lf 3440955)) (node (node (lf 1384615) (lf 125358956118106) (lf 1384615) (lf 1384615)) (node (lf 5302214723) (lf 1022424879901212728) (lf 5302214723) (lf 5302214723)) (lf 1657386792661942320) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3424627) (lf 155655) (lf 155655)) (node (lf 1450153) (lf 125359358771296) (lf 1450153) (lf 1450153)) (node (lf 14698537163) (lf 140754334187576) (lf 14698537163) (lf 14698537163)) (lf 141303419347153)) (node (node (lf 11476770955) (lf 17046757502) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 7600896327959819272246) (lf 7583703057) (lf 7583703057)) (node (lf 14698569875) (lf 1153018271562596372) (lf 14698569875) (lf 14698569875)) (lf 2023641)) (node (node (lf 1237015) (lf 123154228576332) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 9372081009808703979598) (lf 105015642841239) (lf 105015642841239)) (node (lf 8523571287) (lf 140752253747248) (lf 8523571287) (lf 8523571287)) (lf 3260681)) (node (node (lf 14832607381) (lf 139649520484396) (lf 14832607381) (lf 14832607381)) (node (lf 3825606689) (lf 1022408384944848918) (lf 3825606689) (lf 3825606689)) (lf 909411) (lf 3375425))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 9371756731943835041836) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 1022435875822960708) (lf 5436465167) (lf 5436465167)) (lf 679987)) (node (node (lf 9961593089371192508422) (lf 1144008872278605868) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959840803) (lf 9371972910223507357750) (lf 3959840803) (lf 3959840803)) (node (lf 5839052823) (lf 140752253567002) (lf 5839052823) (lf 5839052823)) (lf 1007675)) (node (node (lf 3825410071) (lf 1080981567239487574) (lf 3825410071) (lf 3825410071)) (node (lf 3825639449) (lf 9372081016405773746266) (lf 3825639449) (lf 3825639449)) (node (lf 141302345441489) (lf 120959433932868) (lf 141302345441489) (lf 141302345441489)) (lf 3277077)) (node (node (lf 3422904355) (lf 117659958689846) (lf 3422904355) (lf 3422904355)) (node (lf 5167947843) (lf 140754333941786) (lf 5167947843) (lf 5167947843)) (lf 1859787) (lf 3490125))) (node (node (node (lf 1171591) (lf 12482723847) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 9372080991117006307372) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 17181925596) (lf 62127843434573) (lf 62127843434573)) (lf 1728691)) (node (node (lf 10805715087) (lf 1080962875676033076) (lf 10805715087) (lf 10805715087)) (node (lf 11363716796102272647188) (lf 9371972912422530613306) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777753) (lf 1153035864554209312) (lf 1777753) (lf 1777753)) (lf 9445872513900345000124)) (node (node (lf 14563942553) (lf 1144037459110920197) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 1022413881831981068) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859779) (lf 990910679236673616) (lf 1859779) (lf 1859779)) (lf 3277089)) (node (node (lf 125906229502117) (lf 138550948364346) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393151171) (lf 1022418281489170468) (lf 118211393151171) (lf 118211393151171)) (lf 7315497005) (lf 3342681))) (node (node (node (lf 1384581) (lf 15033491552) (lf 1384581) (lf 1384581)) (node (lf 16040468623) (lf 8265105214304626065460) (lf 16040468623) (lf 16040468623)) (node (lf 1080987069898670280) (lf 1153011674090078222) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8523800663)) (node (node (lf 10403094675) (lf 1144014369836744758) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1144039658134208588) (lf 1499191) (lf 1499191)) (node (lf 1126020867820241050) (lf 1153035864822644772) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 17249067233)) (node (node (lf 12684894363) (lf 1144046255204073479) (lf 12684894363) (lf 12684894363)) (node (lf 16980091061) (lf 1022431474152505358) (lf 16980091061) (lf 16980091061)) (lf 16175128805) (lf 3260721)) (node (node (lf 8486322021408760414342) (lf 131955220676686) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270279) (lf 124807187660848) (lf 14564270279) (lf 14564270279)) (lf 1974511) (lf 3506533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 139653010145376) (lf 3959791659) (lf 3959791659)) (node (lf 981897982089117834) (lf 124808529936464) (lf 981897982089117834) (lf 981897982089117834)) (lf 16174948529)) (node (node (lf 11476885643) (lf 837764097616855084) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 9371783759039157452854) (lf 16174686381) (lf 16174686381)) (node (lf 7852466245) (lf 140750106034196) (lf 7852466245) (lf 7852466245)) (lf 2007257)) (node (node (lf 100615582834835) (lf 138547391594572) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 9298167937122211463254) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 990896383974686776) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 990895282853200020) (lf 113261777895476) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 175925618933792) (lf 1022424877619511318) (lf 175925618933792) (lf 175925618933792)) (lf 1007659) (lf 3547567))) (node (node (node (lf 106501) (lf 3506559) (lf 106501) (lf 106501)) (node (lf 11068532859376786292748) (lf 981879282807177260) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912858300559) (lf 1022435875957178438) (lf 114912858300559) (lf 114912858300559)) (lf 2007267)) (node (node (lf 1187857) (lf 837768495663366196) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 981886979388571706) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 1153018272367902752) (lf 119311441748119) (lf 119311441748119)) (lf 2056379)) (node (node (lf 5972893717) (lf 1008926172358901850) (lf 5972893717) (lf 5972893717)) (node (lf 12416639145) (lf 9298194964217533874272) (lf 12416639145) (lf 12416639145)) (node (lf 1153045214430691536) (lf 140751448539216) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3211543)) (node (node (lf 8338730055520019054755) (lf 126456051843126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778626117) (lf 1022418281220735008) (lf 6778626117) (lf 6778626117)) (lf 1663147) (lf 3244369))) (node (node (node (lf 335879) (lf 622599) (lf 335879) (lf 335879)) (node (lf 8707709976289488486564) (lf 8855256909476329340980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 990879888347234316) (lf 62128917192781) (lf 62128917192781)) (lf 1024117)) (node (node (lf 11879456909) (lf 837769595174993974) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995733) (lf 981897974504865868) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272279) (lf 7231916400593078714404) (lf 15101272279) (lf 15101272279)) (lf 8523735103)) (node (node (lf 50031738707987) (lf 1035953267547095140) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029098) (lf 1022425976460066828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13134604257418382426148) (lf 3227941)) (node (node (lf 8412526040113556504708) (lf 14630469708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 1022431475628900388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980484325) (lf 3473755))) (node (node (node (lf 1646737) (lf 15436144742) (lf 1646737) (lf 1646737)) (node (lf 16040583335) (lf 8412697181293080428596) (lf 16040583335) (lf 16040583335)) (node (lf 8855446076609906933904) (lf 140750105985038) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 7986667575)) (node (node (lf 12013723795) (lf 1035930177802911802) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 9298122896727891165262) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103322218715) (lf 140752253665318) (lf 139103322218715) (lf 139103322218715)) (lf 17248952545)) (node (node (lf 14832328853) (lf 98967589650476) (lf 14832328853) (lf 14832328853)) (node (lf 4228341815) (lf 1022408384810631188) (lf 4228341815) (lf 4228341815)) (lf 1892553) (lf 3522869)) (node (node (lf 3825541159) (lf 123159664394326) (lf 3825541159) (lf 3825541159)) (node (lf 1646789) (lf 124809335144496) (lf 1646789) (lf 1646789)) (lf 17114718415) (lf 3457387)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 139653278580836) (lf 11611234467) (lf 11611234467)) (node (lf 12248998395249496195084) (lf 17181925564) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 958563)) (node (node (lf 9887652990688889487364) (lf 963864887183458348) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030833297) (lf 8043708257722201391158) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531287650483863572) (lf 1153018271696814102) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 2105529)) (node (node (lf 819738705199775878) (lf 981897977524863054) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076626847213796245654) (lf 8855446081551400173658) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287299617) (lf 990906279579484216) (lf 53332287299617) (lf 53332287299617)) (lf 3162383)) (node (node (lf 1318945) (lf 125356405981236) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 124809334931478) (lf 13356277955) (lf 13356277955)) (lf 1941731) (lf 3162439))) (node (node (node (lf 1155205) (lf 11543085063) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 9371873825534146887724) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074416656582) (lf 1022435876628267088) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2023651)) (node (node (lf 5435957263) (lf 963869285364187188) (lf 5435957263) (lf 5435957263)) (node (lf 12282388627) (lf 8265123232001670463546) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 1153022670414479392) (lf 118211661586583) (lf 118211661586583)) (lf 208915598884980)) (node (node (lf 10268893333) (lf 1080983766262743130) (lf 10268893333) (lf 10268893333)) (node (lf 833265998702641304) (lf 9371981942711529554020) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1153045214162190496) (lf 990900782423916606) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3162395)) (node (node (lf 88253503491431971867082756) (lf 12482871354) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 1022425977802244128) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8389533805) (lf 3424597))) (node (node (node (lf 598057) (lf 14362386518) (lf 598057) (lf 598057)) (node (lf 8707709976289488437388) (lf 981883680853688372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461298454544) (lf 990906276626694156) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 958517)) (node (node (lf 14027202705) (lf 981884783251111990) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 1026940568519524428) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272265) (lf 7231952429390097743908) (lf 15101272265) (lf 15101272265)) (lf 1153061709118619886)) (node (node (lf 12550627475) (lf 1144039658604183652) (lf 12550627475) (lf 12550627475)) (node (lf 103916399665325) (lf 140752723214348) (lf 103916399665325) (lf 103916399665325)) (lf 9003074083391570215076) (lf 3227943)) (node (node (lf 10846928731713944436742) (lf 16107044940) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4899528773) (lf 1022418281623388198) (lf 4899528773) (lf 4899528773)) (lf 7584211047) (lf 3277151))) (node (node (node (lf 7379454317793767374980) (lf 16107233392) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071961176731369614) (lf 8855446060660679245876) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 745555) (lf 1153030365788028942) (lf 745555) (lf 745555)) (lf 2023607)) (node (node (lf 7748434236364146507923) (lf 1144016568860000314) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 9298140911126400680014) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138553499295962) (lf 936852088397889584) (lf 138553499295962) (lf 138553499295962)) (lf 3260675)) (node (node (lf 10805747853) (lf 113261241024556) (lf 10805747853) (lf 10805747853)) (node (lf 12819325111) (lf 1022424877485293588) (lf 12819325111) (lf 12819325111)) (lf 1876137) (lf 3227961)) (node (node (lf 11342766245) (lf 138552827412566) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 140754334122032) (lf 1663051) (lf 1663051)) (lf 1657386792662171728) (lf 3408241)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 1532075) (lf 138554572243056) (lf 1532075) (lf 1532075)) (node (lf 1695823) (lf 140752723623998) (lf 1695823) (lf 1695823)) (lf 974931)) (node (node (lf 11610988683) (lf 1035922481221517356) (lf 11610988683) (lf 11610988683)) (node (lf 3959857203) (lf 8412697182392592056374) (lf 3959857203) (lf 3959857203)) (node (lf 7986683991) (lf 140752253534230) (lf 7986683991) (lf 7986683991)) (lf 2056315)) (node (node (lf 963870385950048390) (lf 1135020364721520718) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 8855464095949909688410) (lf 3825655861) (lf 3825655861)) (node (lf 123709890961569) (lf 936853188714823742) (lf 123709890961569) (lf 123709890961569)) (lf 3326223)) (node (node (lf 15100813465) (lf 139650057355316) (lf 15100813465) (lf 15100813465)) (node (lf 14161600707) (lf 1022431474957811738) (lf 14161600707) (lf 14161600707)) (lf 1958115) (lf 3375437))) (node (node (node (lf 122887) (lf 12214902838) (lf 122887) (lf 122887)) (node (lf 130304007577765) (lf 8855419034664868462636) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416623758) (lf 124809335472216) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2056403)) (node (node (lf 3288604689) (lf 1026919680147488820) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 8412724206189379584058) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068054) (lf 140750106132512) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 141304224522429)) (node (node (lf 10805780629) (lf 1144034161180262490) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957909034) (lf 1022398488668962828) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843875) (lf 140752253911108) (lf 843875) (lf 843875)) (lf 3293467)) (node (node (lf 99517413499043) (lf 123157785346106) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 140752723378208) (lf 1630279) (lf 1630279)) (lf 7315693645) (lf 3178841))) (node (node (node (lf 1384583) (lf 14630821978) (lf 1384583) (lf 1384583)) (node (lf 11879637135) (lf 8265069185507607035956) (lf 11879637135) (lf 11879637135)) (node (lf 123709085573265) (lf 1153003977508569102) (lf 123709085573265) (lf 123709085573265)) (lf 16980549861)) (node (node (lf 1812111379) (lf 1035927978913873974) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 1035951066443415628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696388194831515674) (lf 140750106165284) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1148555360443678910)) (node (node (lf 14698373275) (lf 1135033558995271782) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021037) (lf 1022413881966198798) (lf 139100906021037) (lf 139100906021037)) (lf 108203214782563297027211302) (lf 3391789)) (node (node (lf 12282290339) (lf 119860592590926) (lf 12282290339) (lf 12282290339)) (node (lf 5973286981) (lf 1022435873809694758) (lf 5973286981) (lf 5973286981)) (lf 7449927759) (lf 3375461))) (node (node (node (lf 2885902347) (lf 16912539772) (lf 2885902347) (lf 2885902347)) (node (lf 3288703017) (lf 9371981916323250487348) (lf 3288703017) (lf 3288703017)) (node (lf 14698602707) (lf 140752253468686) (lf 14698602707) (lf 14698602707)) (lf 16577781975)) (node (node (lf 10182836929063844724740) (lf 117656804573260) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091735) (lf 9371954909019137376334) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510272591) (lf 1153029268558086192) (lf 6510272591) (lf 6510272591)) (lf 3383707)) (node (node (lf 14832377997) (lf 125355869110316) (lf 14832377997) (lf 14832377997)) (node (lf 139650796044470) (lf 140752723279892) (lf 139650796044470) (lf 139650796044470)) (lf 909421) (lf 3473723)) (node (node (lf 11879653541) (lf 126458467762266) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1022431476971077688) (lf 6107553867) (lf 6107553867)) (lf 1657386792527724592) (lf 3506545))))) (node (node (node (node (node (lf 286727) (lf 3473779) (lf 286727) (lf 286727)) (node (lf 1515689) (lf 126458870415456) (lf 1515689) (lf 1515689)) (node (lf 13893197963) (lf 124807321976894) (lf 13893197963) (lf 13893197963)) (lf 132507057660081)) (node (node (lf 13624254603) (lf 810742499852582956) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 8264979114614571089974) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 981902380672499858) (lf 990893083023835156) (lf 981902380672499858) (lf 981902380672499858)) (lf 2105589)) (node (node (lf 10256632912558071889926) (lf 125353251864652) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 100617327796375) (lf 8265123247394833252438) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523571279) (lf 855787295641944120) (lf 8523571279) (lf 8523571279)) (lf 3293449)) (node (node (lf 14832607373) (lf 100067638165556) (lf 14832607373) (lf 14832607373)) (node (lf 175926021652528) (lf 1022413882503069718) (lf 175926021652528) (lf 175926021652528)) (lf 909387) (lf 3408193))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 9371765739143089799212) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302181903) (lf 124809335308356) (lf 5302181903) (lf 5302181903)) (lf 111830139851395718072385586)) (node (node (lf 13892722831) (lf 1144008871808172039) (lf 13892722831) (lf 13892722831)) (node (lf 3959840787) (lf 9371981917422762115126) (lf 3959840787) (lf 3959840787)) (node (lf 7986667543) (lf 990882088712699936) (lf 7986667543) (lf 7986667543)) (lf 2072827)) (node (node (lf 5972893719) (lf 1135024762768031830) (lf 5972893719) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 8486529217773582450784) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622460577) (lf 140750643232836) (lf 123709622460577) (lf 123709622460577)) (lf 3293461)) (node (node (lf 11208532131) (lf 119858981978166) (lf 11208532131) (lf 11208532131)) (node (lf 6778560579) (lf 1022407286104293408) (lf 6778560579) (lf 6778560579)) (lf 1859755) (lf 3408207))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (node (lf 130304812884133) (lf 819754093328646196) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192783) (lf 1152999579327774732) (lf 62128917192783) (lf 62128917192783)) (lf 9224480056518695862450)) (node (node (lf 11879456911) (lf 1135006071070359604) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447603) (lf 9371981919621785370682) (lf 103916265447603) (lf 103916265447603)) (node (lf 6510288983) (lf 990910676015448096) (lf 6510288983) (lf 6510288983)) (lf 9445872513899808129212)) (node (node (lf 14564139161) (lf 1144037459580928096) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559987) (lf 1022418279878557708) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859747) (lf 140752254009424) (lf 1859747) (lf 1859747)) (lf 3326241)) (node (node (lf 6641602578041397330052) (lf 139650460008506) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007486173379) (lf 124807187562532) (lf 127007486173379) (lf 127007486173379)) (lf 16175177957) (lf 3359067))) (node (node (node (lf 1646725) (lf 15301910628) (lf 1646725) (lf 1646725)) (node (lf 12819194023) (lf 8855401024664405458996) (lf 12819194023) (lf 12819194023)) (node (lf 1008921229322158224) (lf 1153012773601722382) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8523800631)) (node (node (lf 12013707411) (lf 1144014369970962486) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 1135039055815114828) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020867820175514) (lf 140752253648932) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 141304358904033)) (node (node (lf 14832378011) (lf 1144052852743716988) (lf 14832378011) (lf 14832378011)) (node (lf 16980091053) (lf 140752723230734) (lf 16980091053) (lf 16980091053)) (lf 1892581) (lf 3309873)) (node (node (lf 1384489) (lf 138552290541646) (lf 1384489) (lf 1384489)) (node (lf 1646791) (lf 1022424879364341808) (lf 1646791) (lf 1646791)) (lf 17114718439) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 3959775267) (lf 126459138850916) (lf 3959775267) (lf 3959775267)) (node (lf 44535388921869) (lf 124809066807384) (lf 44535388921869) (lf 44535388921869)) (lf 141303419117745)) (node (node (lf 13624369291) (lf 837764097751072812) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 981884780365316150) (lf 16174686377) (lf 16174686377)) (node (lf 5973254165) (lf 990896381558767636) (lf 5973254165) (lf 5973254165)) (lf 2007225)) (node (node (lf 118207768879251) (lf 139646903238732) (lf 118207768879251) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 9372081014206750490710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288977) (lf 1153025970560024632) (lf 6510288977) (lf 6510288977)) (lf 3244301)) (node (node (lf 990895282853200012) (lf 117659824472116) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1597507) (lf 1022425977131155478) (lf 1597507) (lf 1597507)) (lf 614443) (lf 3457347))) (node (node (node (lf 172037) (lf 3539327) (lf 172037) (lf 172037)) (node (lf 11068532857727317475340) (lf 1008900880974053420) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858267791) (lf 124809335324742) (lf 114912858267791) (lf 114912858267791)) (lf 2007251)) (node (node (lf 1140973581) (lf 98964972601396) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 1008908577555447866) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 846777895753285664) (lf 135804250415303) (lf 135804250415303)) (lf 2072701)) (node (node (lf 3825475609) (lf 1026940570734198874) (lf 3825475609) (lf 3825475609)) (node (lf 12416639129) (lf 9371981940512506298464) (lf 12416639129) (lf 12416639129)) (node (lf 1013430876934635680) (lf 120960776110168) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227927)) (node (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 124807187529760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9224444023323630321834) (lf 3260753))) (node (node (node (lf 204817) (lf 1105996) (lf 204817) (lf 204817)) (node (lf 8707655931444491223180) (lf 9371765743541136310324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418129) (lf 1153018271025725452) (lf 62127843418129) (lf 62127843418129)) (lf 8389566517)) (node (node (lf 14026940557) (lf 837769595309211702) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 1026933971449659468) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509721) (lf 7969786163542802956324) (lf 123709622509721) (lf 123709622509721)) (lf 14093884496544902529086)) (node (node (lf 50031738707979) (lf 1035953267681312868) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150619963546) (lf 1022431474018287628) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 107598678076771388835266596) (lf 3260709)) (node (node (lf 8412526040113757855876) (lf 15033172044) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466154191170060422) (lf 1022435873675477028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906676909) (lf 3490139))) (node (node (node (lf 1384601) (lf 16107044869) (lf 1384601) (lf 1384601)) (node (lf 855780697633505422) (lf 9371927873127721943092) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1080987069898621072) (lf 990896381156114446) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2089207)) (node (node (lf 14161207443) (lf 1080966174076698682) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 8265123242996786741326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305051) (lf 846777896827027504) (lf 15101305051) (lf 15101305051)) (lf 1157564759124345056)) (node (node (lf 12684845197) (lf 100067101294636) (lf 12684845197) (lf 12684845197)) (node (lf 8523341883) (lf 1022413882368851988) (lf 8523341883) (lf 8523341883)) (lf 1892521) (lf 3408183)) (node (node (lf 3288670245) (lf 125358687682646) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 140749300326448) (lf 14564335817) (lf 14564335817)) (lf 2089199) (lf 3506539)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 131956831289446) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531386380) (lf 1022424880303865918) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 958547)) (node (node (lf 9887797105876965343236) (lf 981879285692973100) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080961228892078224) (lf 8265069186607118663734) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1531287650886516756) (lf 140750106050582) (lf 1531287650886516756) (lf 1531287650886516756)) (lf 17248755897)) (node (node (lf 963853893275631750) (lf 1008919575289135182) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651826838) (lf 9298167939321234718810) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401054597152) (lf 1153035866164822072) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211535)) (node (node (lf 6509830169) (lf 126455917625396) (lf 6509830169) (lf 6509830169)) (node (lf 13624713411) (lf 140754333909014) (lf 13624713411) (lf 13624713411)) (lf 2056429) (lf 3227975))) (node (node (node (lf 1220741) (lf 12080685108) (lf 1220741) (lf 1220741)) (node (lf 103915460059301) (lf 9298122878036193493036) (lf 103915460059301) (lf 103915460059301)) (node (lf 936862535504150670) (lf 124809335406672) (lf 936862535504150670) (lf 936862535504150670)) (lf 2023635)) (node (node (lf 2214731789) (lf 1008905281503756340) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 8412697184591615311930) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 855787294031331360) (lf 135804116066455) (lf 135804116066455)) (lf 208915598884972)) (node (node (lf 10805780631) (lf 1135026961791287386) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 9372026978707803340900) (lf 1531963) (lf 1531963)) (node (lf 9445746396616225063072) (lf 1153040264614051902) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3195163)) (node (node (lf 88255274378863047984037892) (lf 113262180548666) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 1022431475360464928) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584194637) (lf 3473749))) (node (node (node (lf 79791760605869320014184452) (lf 14362001415) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819243179) (lf 1008905279020564532) (lf 12819243179) (lf 12819243179)) (node (lf 101553901350691461164236816) (lf 1153035863212032012) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2072821)) (node (node (lf 7674638256168252850316) (lf 981884783385329718) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996881045) (lf 1080983764853276748) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272217) (lf 1153022670682914852) (lf 15101272217) (lf 15101272217)) (lf 9445881521099734106302)) (node (node (lf 14698111123) (lf 1144039658738401380) (lf 14698111123) (lf 14698111123)) (node (lf 12685107381) (lf 140754333827084) (lf 12685107381) (lf 12685107381)) (lf 1892455) (lf 3309863)) (node (node (lf 10847144904496058220550) (lf 16912449612) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 124807187578918) (lf 5436416071) (lf 5436416071)) (lf 8523751535) (lf 3318163))) (node (node (node (lf 1006739467) (lf 16912449541) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731336846) (lf 9298167918430513791028) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 680003) (lf 990906276760911886) (lf 680003) (lf 680003)) (lf 17114783975)) (node (node (lf 1220629) (lf 1144016568389681159) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 9371927887421373104206) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510305367) (lf 140750106263600) (lf 6510305367) (lf 6510305367)) (lf 3416479)) (node (node (lf 12684894357) (lf 117659287601196) (lf 12684894357) (lf 12684894357)) (node (lf 140200551866551) (lf 1022431474555158548) (lf 140200551866551) (lf 140200551866551)) (lf 1974473) (lf 3359035)) (node (node (lf 11879653543) (lf 139652339056726) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 124807187726392) (lf 5302231115) (lf 5302231115)) (lf 1657386792662171696) (lf 3441009)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 1400971) (lf 139654083887216) (lf 1400971) (lf 1400971)) (node (lf 5436465223) (lf 140754334236734) (lf 5436465223) (lf 5436465223)) (lf 974899)) (node (node (lf 11611021453) (lf 1080958477495304236) (lf 11611021453) (lf 11611021453)) (node (lf 3557187619) (lf 9371927874227233570870) (lf 3557187619) (lf 3557187619)) (node (lf 5973401623) (lf 1153018271965249562) (lf 5973401623) (lf 5973401623)) (lf 1024123)) (node (node (lf 1253401) (lf 1144027564110495822) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 9371972930014716657754) (lf 31339772813353) (lf 31339772813353)) (node (lf 141302345474257) (lf 972881985733853246) (lf 141302345474257) (lf 141302345474257)) (lf 3178773)) (node (node (lf 15100813457) (lf 102266795671606) (lf 15100813457) (lf 15100813457)) (node (lf 14161633475) (lf 1022435873004388378) (lf 14161633475) (lf 14161633475)) (lf 2056431) (lf 3391821))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 9371927868729675431980) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071970524325265550) (lf 140752723837016) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2056371)) (node (node (lf 5436088337) (lf 1035926879268028468) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 9298167921729048674362) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 990896382364074016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104127525053)) (node (node (lf 12416393365) (lf 1026943869269082208) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957909018) (lf 1022399588180606988) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 811075) (lf 990906280519008326) (lf 811075) (lf 811075)) (lf 3178785)) (node (node (lf 125905692565667) (lf 125356808634426) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687948871) (lf 140754333990944) (lf 56630687948871) (lf 56630687948871)) (lf 7315693613) (lf 3211609))) (node (node (node (lf 1646727) (lf 14630469639) (lf 1646727) (lf 1646727)) (node (lf 16040468647) (lf 8855364995867386429492) (lf 16040468647) (lf 16040468647)) (node (lf 132505178595473) (lf 1153006176531857422) (lf 132505178595473) (lf 132505178595473)) (lf 16980549813)) (node (node (lf 1812127763) (lf 1080963975053443126) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 1080987063388209228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733439131) (lf 990896382632509476) (lf 121510733439131) (lf 121510733439131)) (lf 17249067261)) (node (node (lf 981886983751221386) (lf 1144040758115811430) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16980091067) (lf 124807187382286) (lf 16980091067) (lf 16980091067)) (lf 15503777959) (lf 3440941)) (node (node (lf 15503515811) (lf 123159127523406) (lf 15503515811) (lf 15503515811)) (node (lf 5973352521) (lf 140752723427366) (lf 5973352521) (lf 5973352521)) (lf 8523735119) (lf 3391845))) (node (node (node (lf 5033385995) (lf 17046683653) (lf 5033385995) (lf 5033385995)) (node (lf 3288702993) (lf 9372026952319524274228) (lf 3288702993) (lf 3288702993)) (node (lf 14430134467) (lf 7674566191972782178324) (lf 14430134467) (lf 14430134467)) (lf 16577781943)) (node (node (lf 12147925139) (lf 119852807847941) (lf 12147925139) (lf 12147925139)) (node (lf 135802505339063) (lf 9371972923417646891086) (lf 135802505339063) (lf 135802505339063)) (node (lf 8523620439) (lf 1153030368069730352) (lf 8523620439) (lf 8523620439)) (lf 3178761)) (node (node (lf 14832607393) (lf 126455380754476) (lf 14832607393) (lf 14832607393)) (node (lf 4228325425) (lf 140754333892628) (lf 4228325425) (lf 4228325425)) (lf 893027) (lf 3506491)) (node (node (lf 12416524453) (lf 131956025983066) (lf 12416524453) (lf 12416524453)) (node (lf 5302214667) (lf 1022435875017654328) (lf 5302214667) (lf 5302214667)) (lf 16175194321) (lf 3539313))))) (node (node (node (node (node (lf 286731) (lf 3506547) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 131956428636256) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 124807724630084) (lf 14698504387) (lf 14698504387)) (lf 17248952529)) (node (node (lf 10403045515) (lf 819749699107340332) (lf 10403045515) (lf 10403045515)) (node (lf 11879686313) (lf 8855274924974350483510) (lf 11879686313) (lf 11879686313)) (node (lf 5973368901) (lf 855787293226024980) (lf 5973368901) (lf 5973368901)) (lf 17248985305)) (node (node (lf 10256777027746147745798) (lf 126452763508812) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015642742935) (lf 9298140915524447191126) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523538511) (lf 936852088934760504) (lf 8523538511) (lf 8523538511)) (lf 3326217)) (node (node (lf 846764701211852940) (lf 102266661453876) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 175926021652512) (lf 1022418280549646358) (lf 175926021652512) (lf 175926021652512)) (lf 909355) (lf 3473729))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 8043618180232095678508) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364581849158054887438) (lf 140752723673156) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 2023669)) (node (node (lf 13892706443) (lf 1144008872412823596) (lf 13892706443) (lf 13892706443)) (node (lf 12282405043) (lf 9372026953419035902006) (lf 12282405043) (lf 12282405043)) (node (lf 103367511405016791359471638) (lf 846773497706709024) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2089211)) (node (node (lf 2214797333) (lf 1135024762902249558) (lf 2214797333) (lf 2214797333)) (node (lf 101717107974297) (lf 9298185957018279116896) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345441441) (lf 140750777450566) (lf 141302345441441) (lf 141302345441441)) (lf 3326229)) (node (node (lf 12013838499) (lf 123157516910646) (lf 12013838499) (lf 12013838499)) (node (lf 5167980613) (lf 1022408385615937568) (lf 5167980613) (lf 5167980613)) (lf 2056395) (lf 3178833))) (node (node (node (lf 1368199) (lf 622597) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 8264961099116549947444) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 5903624713299868942348) (lf 53331750395977) (lf 53331750395977)) (lf 2007157)) (node (node (lf 14026940559) (lf 1144013270325116980) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 9372026955618059157562) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288969) (lf 140752253616160) (lf 6510288969) (lf 6510288969)) (lf 9335178535360133824700)) (node (node (lf 7969822190145161576596) (lf 1144037459110920199) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559963) (lf 124807187365900) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 140752254074968) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 8412490009117514285188) (lf 13825065036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023109831) (lf 138001327095844) (lf 127008023109831) (lf 127008023109831)) (lf 16980517101) (lf 3391835))) (node (node (node (lf 1253521) (lf 15436128358) (lf 1253521) (lf 1253521)) (node (lf 12819193999) (lf 9298122882434240004148) (lf 12819193999) (lf 12819193999)) (node (lf 1080978823360086160) (lf 1153018271159943182) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 7986798679)) (node (node (lf 14161191059) (lf 102263507484730) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 1144046255204073548) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224362949183415074970) (lf 1153018272770555942) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 17249050865)) (node (node (lf 10403094669) (lf 1144052852273938439) (lf 10403094669) (lf 10403094669)) (node (lf 1135011022429913260) (lf 140754333843470) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1974503) (lf 3424565)) (node (node (lf 2751782949) (lf 139651802185806) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 1022431476434206768) (lf 14027399365) (lf 14027399365)) (lf 16040911055) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 3959775243) (lf 131956697071716) (lf 3959775243) (lf 3959775243)) (node (lf 44535388872717) (lf 15235514556) (lf 44535388872717) (lf 44535388872717)) (lf 9445818464107209818288)) (node (node (lf 7453250302387237781643) (lf 94566926090284) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 1008906378532192310) (lf 16174686353) (lf 16174686353)) (node (lf 1531287650886631492) (lf 1153035863748902932) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 16443449529)) (node (node (lf 118209782161559) (lf 139647037456460) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 8412724223781565628506) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288929) (lf 990899682509619256) (lf 6510288929) (lf 6510288929)) (lf 3260685)) (node (node (lf 990895282450497676) (lf 119858847760436) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4765294659) (lf 1022431474689376278) (lf 4765294659) (lf 4765294659)) (lf 109412288176133264657432618) (lf 3490115))) (node (node (node (lf 303109) (lf 11543085061) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 1080958476085723180) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 140752723689542) (lf 131405666967695) (lf 131405666967695)) (lf 2007219)) (node (node (lf 2214731791) (lf 98965106819124) (lf 2214731791) (lf 2214731791)) (node (lf 12550856883) (lf 8043708259921224646714) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 7674674284960909033504) (lf 119311441649815) (lf 119311441649815)) (lf 1711436586065756268)) (node (node (lf 5972959257) (lf 1026940570868416602) (lf 5972959257) (lf 5972959257)) (node (lf 12416622761) (lf 9372026976508780085344) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214430691488) (lf 140751985410136) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3277079)) (node (node (lf 55528894308389) (lf 138550679928886) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907571876035) (lf 1022421579755667488) (lf 125907571876035) (lf 125907571876035)) (lf 1941613) (lf 3342673))) (node (node (node (lf 335889) (lf 13825515598) (lf 335889) (lf 335889)) (node (lf 8707709976289488486540) (lf 8264979113515059462196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192777) (lf 140750105968652) (lf 62128917192777) (lf 62128917192777)) (lf 958565)) (node (node (lf 11879587985) (lf 100064484229174) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 1144027563506122828) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384969) (lf 990888686051000356) (lf 14564384969) (lf 14564384969)) (lf 141304358953151)) (node (node (lf 1270046982567772170) (lf 1080989263820882020) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224218816401005428890) (lf 1022435872064864268) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16443547813) (lf 3309861)) (node (node (lf 1368103) (lf 15301640268) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 124809335046180) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16980484269) (lf 3162463))) (node (node (node (lf 1646745) (lf 16107217008) (lf 1646745) (lf 1646745)) (node (lf 1071961176731369638) (lf 8412724202890844700724) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728595) (lf 1153029266276384782) (lf 1728595) (lf 1728595)) (lf 2023655)) (node (node (lf 12013756563) (lf 1135009369605242938) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 8412697195586731589710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 1153022671488221232) (lf 16980353243) (lf 16980353243)) (lf 3162371)) (node (node (lf 14832328845) (lf 102266124582956) (lf 14832328845) (lf 14832328845)) (node (lf 8523341879) (lf 124807187431444) (lf 8523341879) (lf 8523341879)) (lf 1974501) (lf 3424567)) (node (node (lf 3825541157) (lf 126458199326806) (lf 3825541157) (lf 3825541157)) (node (lf 1712329) (lf 140752723509296) (lf 1712329) (lf 1712329)) (lf 1958095) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 138553901154406) (lf 11611234443) (lf 11611234443)) (node (lf 12249124496039062568972) (lf 1022435875420307518) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 958515)) (node (node (lf 9887797121270329483268) (lf 1008900883457245228) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466419) (lf 9371873831031705026614) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 990896381692985366) (lf 1761367) (lf 1761367)) (lf 1777849)) (node (node (lf 7896026202252887867526) (lf 1026933973798649934) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 9371954915616207143002) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890961617) (lf 990910677626060856) (lf 123709890961617) (lf 123709890961617)) (lf 3244303)) (node (node (lf 6509830161) (lf 131953475846196) (lf 6509830161) (lf 6509830161)) (node (lf 14161584323) (lf 124807187480602) (lf 14161584323) (lf 14161584323)) (lf 1941707) (lf 3260743))) (node (node (node (lf 1351813) (lf 12080021511) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 8265123224305089069100) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781587041621250719886) (lf 140752723771472) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023603)) (node (node (lf 3288473613) (lf 1008905281637974068) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 8855419042361449857082) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068102) (lf 936852087324147744) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1711436586065756268)) (node (node (lf 12416393367) (lf 1135026961925505114) (lf 12416393367) (lf 12416393367)) (node (lf 34638576050203) (lf 9372081028500401651824) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 140752253861950) (lf 1859683) (lf 1859683)) (lf 3244315)) (node (node (lf 88255274414891845003001860) (lf 117660227125306) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125357547602052) (lf 1022435873407041568) (lf 125357547602052) (lf 125357547602052)) (lf 7584194605) (lf 3490133))) (node (node (node (lf 1187975) (lf 14362402902) (lf 1187975) (lf 1187975)) (node (lf 11879669903) (lf 1080962874132234292) (lf 11879669903) (lf 11879669903)) (node (lf 123709085573321) (lf 140752253452300) (lf 123709085573321) (lf 123709085573321)) (lf 2007269)) (node (node (lf 1204243) (lf 1026920779524898870) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 1144034160575987788) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008925627905540248) (lf 855787294299766820) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1153061709118619838)) (node (node (lf 12550627467) (lf 1080990363332509798) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021045) (lf 1022398488803180558) (lf 139100906021045) (lf 139100906021045)) (lf 13208400242012121219142) (lf 3326247)) (node (node (lf 11342766243) (lf 17046683724) (lf 11342766243) (lf 11342766243)) (node (lf 5973286983) (lf 1022424878693253158) (lf 5973286983) (lf 5973286983)) (lf 7584211023) (lf 3490145))) (node (node (node (lf 1812045835) (lf 16912523388) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176328683662) (lf 9371954894725486215220) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 679955) (lf 1153035863346249742) (lf 679955) (lf 679955)) (lf 17114783959)) (node (node (lf 3556941843) (lf 1144016568994218042) (lf 3556941843) (lf 3556941843)) (node (lf 101717107957911) (lf 8412724217184495861838) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510305359) (lf 1153025970023153712) (lf 6510305359) (lf 6510305359)) (lf 3514795)) (node (node (lf 14832378005) (lf 119858310889516) (lf 14832378005) (lf 14832378005)) (node (lf 17114325179) (lf 1022435872601735188) (lf 17114325179) (lf 17114325179)) (lf 1974441) (lf 3391803)) (node (node (lf 12416524455) (lf 123159932829786) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 1022421581366280248) (lf 6107537483) (lf 6107537483)) (lf 13577312605488510795824) (lf 3457393)))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 139654889193596) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 1022425980218163268) (lf 44535523106831) (lf 44535523106831)) (lf 811091)) (node (node (lf 774698310208405636) (lf 1135001673023848492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 8412724203990356328502) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 140750106083354) (lf 48934106488855) (lf 48934106488855)) (lf 1040507)) (node (node (lf 1677910037) (lf 1008923973335646294) (lf 1677910037) (lf 1677910037)) (node (lf 3825655849) (lf 9371981937213971415130) (lf 3825655849) (lf 3825655849)) (node (lf 123709890896033) (lf 120959031279678) (lf 123709890896033) (lf 123709890896033)) (lf 3195157)) (node (node (lf 123156108083344) (lf 12214435894) (lf 123156108083344) (lf 123156108083344)) (node (lf 8338874188302428700867) (lf 124809334964250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958091) (lf 3440973))) (node (node (node (lf 319495) (lf 12482723845) (lf 319495) (lf 319495)) (node (lf 130304812916909) (lf 9371954890327439704108) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 140754334449752) (lf 1712209) (lf 1712209)) (lf 1859795)) (node (node (lf 5436219409) (lf 1035926879402246196) (lf 5436219409) (lf 5436219409)) (node (lf 11363716797751741530148) (lf 9371954898024021098554) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108004270018969750) (lf 1153025968949411872) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 9445872513900345131228)) (node (node (lf 14563877013) (lf 1135030260326170720) (lf 14563877013) (lf 14563877013)) (node (lf 11585104751532957843482) (lf 1022405085738827788) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876195) (lf 1153035867104346182) (lf 1876195) (lf 1876195)) (lf 3211553)) (node (node (lf 125906229436579) (lf 126456320278586) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 1022408385884373028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389501005) (lf 3227993))) (node (node (node (lf 1187973) (lf 14630838362) (lf 1187973) (lf 1187973)) (node (lf 12819243151) (lf 9371873829932193398836) (lf 12819243151) (lf 12819243151)) (node (lf 132506252353737) (lf 990879888481452046) (lf 132506252353737) (lf 132506252353737)) (lf 16443547829)) (node (node (lf 3422773267) (lf 1135007170581987382) (lf 3422773267) (lf 3422773267)) (node (lf 9002857884217955877012) (lf 1135030259721961548) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733373595) (lf 990899681167441956) (lf 121510733373595) (lf 121510733373595)) (lf 141304359002353)) (node (node (lf 10805797013) (lf 1144040758250029158) (lf 10805797013) (lf 10805797013)) (node (lf 12685058221) (lf 1022424877082640398) (lf 12685058221) (lf 12685058221)) (lf 135805189808295) (lf 3457325)) (node (node (lf 127005875298467) (lf 125358150811726) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 140754334040102) (lf 13490512069) (lf 13490512069)) (lf 17114734831) (lf 3424613))) (node (node (node (lf 9597722763) (lf 17046741118) (lf 9597722763) (lf 9597722763)) (node (lf 7583703085) (lf 9372080995515052818484) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 6493992585651732906004) (lf 14430134419) (lf 14430134419)) (lf 16577650871)) (node (node (lf 12147957909) (lf 119855693643852) (lf 12147957909) (lf 12147957909)) (node (lf 101717107859607) (lf 9371981930616901648462) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523620431) (lf 1153035865627951152) (lf 8523620431) (lf 8523620431)) (lf 3211529)) (node (node (lf 12684796045) (lf 131952938975276) (lf 12684796045) (lf 12684796045)) (node (lf 4228325409) (lf 1022405086409916438) (lf 4228325409) (lf 4228325409)) (lf 893003) (lf 3522875)) (node (node (lf 1384613) (lf 138553095848026) (lf 1384613) (lf 1384613)) (node (lf 6107521035) (lf 124809335210040) (lf 6107521035) (lf 6107521035)) (lf 132507191877809) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p27345 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc58ac0c704e5299e35386ab14ce2b241b58aa8961b0da4353863d0c621aac022804712d223c418b837111c12c2e17788270edf20343b74b07924e15dc2ba8b0d160e0cb45854b0d8b3a249c30780c70b52307458582f904e12c2e60e86a70d560dea583c5a90b3a01cc6c9804304e12c0e40688030c492be640587be95e71cf4544c80f0e25290e3df8a3590161d024a0c6a70b521674355837b04dd249e2bb83bd0aea18c4314860b12821a6452189270662050409b832d05161aac5338547039a28d2533c36d06de2a2251acc1d04be18ec31885a70b3a12ec21c8af90d560d9c5338af314692be627e85070a662be2493c5770c6218a434c8a430c161aa431d85a70b3a0a3c0398d8b008a12f44934a438d4e25a43558547051e0a2c0398a4306620d9c0e68a7f15e706c45e349419c6215d42bb86a7128225a43548b230c16169c2ce84d5099601cc58680c50872140458149418c1615dc2ba86a90b4e16744a084d50996249a575c7a9126f20443854927926e140c282892715d601cc0628438926f24dc58380730a0e031421c8af29283182c2bb85750d52169c2ce8941162a24dc27f84fd15e62c1c21c84d1018a01ca4a0c5770aea13e44a084d10a062c2a4a0c9411c3538661b38c1295d3050c4a6c0cf00e5245e0688072877b304c71586290c6238a42b385750aee1a642b7859d180638b470c8e330c1e0ef42658e30877b388c2d3859d15d201cc6c58043129a24846188437077a245a574cc390d52169c2ce80c516ce10e42118ae915dd38de2858e309c6b1c2c408872a9c67182c1c18bf29c3318a43188e290d321aa470c4e3198861aa42794e2d8c6218a471486990d5238b470cc4d51c3138be1d0848e9c5b38a42b786a7180615d42bb8e1f07060a3c5f9492f925e24b40394ae98a06141457447498e921bfa714c6970aea15bc7144e2b977a05f46214e29987e310c0c18b7d091a30a41dcc0390771389e380880b0f55389614980729c4730e401c803318522d5420789049c43010c13b474b90161d2a70fc95312aa01ca70ec0c700e5386e14780729c3313cc6214d579aae0e1270bc20b067d38561458e138bc609ca708c317061e03a409b8114869b0d641a64e0f82c605c465e4dd18d4e17b46e84e0d819e067a3dcc80d0f71382e3c5877e8fcb1fe43f24db58d460dc46da4e0990421dd4366c69f0d9a187419d4e0788d2204a702c5f504f209ba701c6a306d636d2700c0d308da01c414a4c2f877a30ba6ffc6410b5937f60f082709bf703140544df98b4618fc2734df7877a155a6fac3eb00e5354635587eb069e354c15a82b71b991cce40787328e071c0c02a47eb8d5616ac10f82211aa11dce0cc83250e82202c3b946fb8df61d622c7c7eb0b1d37ce2ef86d29bc317242018de09be3178c1374def89d61b0c31684e09bdb19dc3694dcb8d56190c15a82b71b9613a240ac6ab09da056c27284e30b56190c1a846f58dea20526f5c4430bed37a610d85ac9bcf1aac10d83770bda0d2c31b86da8f8b208c3e24de5878e35323ebc815102e1e1237bc6f70fad378e2df86ae897f19fc18b44b9897e18d425c4de18bc216b26efc4050802009a357c69f0d5e37766db8dd89bb70f1c33d856104d210f26ecc69f0cc21764366455b8a76156a6ebc5410bce0f1c33d85609bab16fc35cc64b0d71374e36f86d49ba30ddc36a4dcf86f21b523f3c6fb0fce163a3e6c6f70f991f1e40b87c69b9b10246e5c407004d372613f85f49b8f150c2a280268f431fe43d04dc58bea370e40a88170fe537066aa87f09b7f17546dec69f0d9936ee13f85f69b73086c1394d958a7e17346ca4db79b6220823f4c7e90b1d36d614f833a9b671f146d8c823102536be07081008e071fbc3814dad8566191407683109b570e4c1e54da9806e07cc0d281c885c30bec19942d785ae18bc1704da790221cfa073c47b09c5039607380e50c89000e0008003029d3696154834a9b47044c33f81149b430a9c1884d4d8cfa35326cfc6370c8612da6cec035027a01ca6c7c55d07ca363a6cdc1a5038d366632c82da876714fc2a183b29b2f07d40f9824a9b2b1aac10a85ac848f00cc123809e9b1f011c6c74d93808e07dc0394d918bda0dea6c7c1e3004a0f326c6c60708d9362e02483e500e50b3616683329b1305cc0bc82de8e9320443a44d8583e636126c3c141033d361602381a503c51e4e40787928d6f1bec40986b69b071a942e5865b0d8136061f780729aff35fc35b88130df61dd43ff833b0b1218926bfc57d0b02189419d8d7d900620343bc4d698d5235a23f6c7a30b1e1bdc3f64d7b8bde10f26bcc671099e12da234c8230ee9118e231806b08d135de22083f50829353e6a784e89ac314e432885bd1ac135d618d83869ae70aa416f4d718f8a11cc1d586fb0f62123a6b7c091035a09426b6c72d10161c5a3c4c67f0c891be637c8788838307040394d6b8d5211ec6b4c40309c1359e354847b080613a26b2c64d0b821ac26afc33d0c2e357a6b1c8250eef205c3bb4d6183621532691c3ab1a45357e19f85810d610d3610a834c9abb1c4c40787a69ab7163c41287e9902e1fa26acc39307be195c1da4d578f06355641188208d6b170435a4d5389ce190c1a74d5189ce353e2408483004d35362a085e903c215826a5c6790db53526033806d0529) (q (ReplayFast.packedGroup 6 0xe641e54089811202a2720c5bd036208a271fca0909f227fa591c6a10d3e2c8a71dce3b1c7b012425c4ce5865a339270dc01f080a386a71dc671097212ec1cd83ca9c6f14d44a0c4d3128138c609c81370d3138a626884bc9afb134425c4ce5865601ca5efc045008e0c5a4a6c5e108ba183a3bfc77f0f16253235bc69d0d6d1dd634e8bde8df71bec3ba4cd58c5a12ac34c4821904620846ec4c3f8a721f6c2a548318c9216e4358c69d0d611a6e336869a8fc31f84481856f19aa20c461f88e911722264105836d11ce235c6da877f0f1620b46ec894b8ace252a61fc8771062240c66a869d0ade16e432486b11026208c61f88e719ca232e1b7836d1195339634e85b90c921ac440988230eea1abc2b38d7d1136241c4754c3f904220c44818cd50fc222ac1b3836d187e3482418c56f10ca21dc4818cd5077a15bc3f08ce511ce1a742dc86490d62204c4118775107620c4483884099cb178c34e88b91156221446385b90c9219b46e788a90d6e241a66ace090fc220d261fc3691bb230c62b388bc985319b46e847e190ee0aec481806100c60ef43f0836718520ccc71b4c299206178c2b786731b9e30c4614895311d20db46904c29806e30a466d8d2103620db44454c398ed21d7e3fc875e98631934481856f06d2159c618864d006e16e461486af19b606c444d4c29806e30a445147e190ee193415d89030ade018403183bd043638a41998cd50fc218dc336866f06960d440b88ce512a6235c44c894b06de30e23f0c0610576018c199856f1ba21f844a988d706360dbc68647e19ba2018415d8063066621dc481856f1c6216e434e864d0d62206c3fc87e10a72159c2a58c3f036238e61b788869c63018415d8063066638c266ac37706d21934481856f0ace3354618c9531862226266ace31187f19342dc86af006e226c66a8c3e9c6f00d401b8e3399b6322c15e8d089c6300dc47188a319ab0c6c0d88cd49c53086c481856f077a0abc1b9834b06a205c44328ce5806e20c40d88ce49c4f00d401b8e1996de2f1415e8bf49c130d546d8c035006e36ae32c8d729afb235c3248c3f91ae23642dc86ae8d671a743594c398b821aba118c2310b5930c62e086af129530a60d88cda983b178422c860e97bf1ac46d88e088d6f1adc3ba4b95903e1be41c24b7d89521912401c1cf04dd121e32785bd0a721a8c483829f0eea1de4411880d0fb6200c2a486250912121c5bb493f836224fa473c65911cd25364168dd8927f16f429c865105320c6c2a58927857e246e3f087f90ed1241e1058e02920700cc01b828b042209323aec7df101a1d7247fc29906360bb247ccd7d0c49239e01a8037054e0ca416e48d183622f123d3ce2900a91d1612b825f06a11c4e02a8e29012d1b562f1821b06e609da34dc5df0da90f3e2348782877b0ef41e7869b0e8a00cc01c870b12151a6e1e780330072159c1de86a70d361aac2dc86490f4e1c4c385890711ce1efe1b686ae8e2719242dc85390e2624323d3c3bd079e1d1635486a70f4e1d1449a89650f7e1164282891a8f7f13e449f47ab8ff21f823d3c90d11fe13e448184590a0a23e23a2c6490b7214e434d871387561eac2a4470b987230a42078b548e0317642ab463d90161c0402a46318f5e06643c087448b53114c7138054879f0f3c31486310aea15dc2ce85a90c1e0ef449388d111aa159c34d863d0be22ef438586970e2601cc09f87bf0b3a183c14587a68e9301543a481b28f7f19242dc853905ba06b42a587ab8d621ea63ef880d10311e9e3558e188e27300c0968c39017a032c0628b5516ce01d401d80a30e26203c39e8e3703311c2e61c86290c6223545de80bd0d3230fc1ee812f0a26114c3d587a70f52202c40788110f7e1c4c38584c9092e25341e68393185200c41d5848d16fa310c6ce8181018a2d545b38075012925366188041093e2e5409b8073019603145aa8b6700ea028a1e7c6290c6215d42bb859d0b52183c46888d50ace17c420d8c39177a02f460e8699187e0f7409785131b560f3c5ef8c31018a01040398d9d026e2df44a68b949b5730e461f83dd083618ec318849709921efc40587ab08aa36ac5ef84bd018a38b609b80729b5736ac614840f16aa310c0c0848d16f9307661c8c1d09a201cc062842316cd307661c841b079e10746184a439486132246acae911aa1a624a6c0d9093e132408387bb0e53203c394494189aa01ca46ac141129923462ce85a70086012421b88d10d2e23545ef89409003205c400862497bf30e4618841f16cd250631d8045009218c425e8911187e127c61848d5808a2e52468c5a7008616740248437008e011435486a70c7a18c418988d1172a23541738c0291ab011c5ef48d191aa234428288e48b530ef42ba8e2d0c6218a460e86990c16159c2bb8547187e16a40398d9d065a2df44a081e3004a0ed42468c28946b066451a872c8e3f204438f4e2d88c238c2715c055012638a649b86fe983b182c34b8c1d01a2300c5838bf2983b1a5c305857718062fcc2d4807302862c1e1c18bbc8b53167402185a9160d299e06c8106924f15dc2ba86310b52167431489270c1e299c34c8b0d183a38c2711c1390225369e6d3870a9c370f3421e4c1d89aa2f1e2308072961b010c583c04704e1299e2ce89270c1e15dc2ba85a9160e0da45868a67065a) (ReplayFast.packedGroup 6 0x27a79ac47b09753cce24286449e6315ec6de4f2f81ba0412796c07901453cae17d81189e53392c25d4f2781e6009a792c2670b59299e1ef8a669e4708e40e34dff8d56086c2f78dff069d3c461578f109e4311c42484dcf9b9e09ca78fc13502313c762f381df0ac13c6e07d8f198e3e1caa78bc2991d9d3c5610d8ee29e2716ec7744f1186e6086c1a84f0f87ee105a77bc6731ded3c3615783731db13c2e07481149e130c6c14c82ee9db3086c76c4f0786523bfa782c21506b20d2a781c5cf0d813bde32c8ef69e0306c4328854a9dff0a9c6cc4efd8c961aca77dc65d0d811fde33c85ed0fed3be632a86989def0ca434c4ef5854e0ca416c4ef38422093a778c21104e53bbe10885ac9ddb06c415f4a2f8b7e28ba775c5ed06ee1b6a774c3ab0a993b9e0e182de9dcb0d541548eac9dc70d546d24ee18692191276fcddf0b5939d632f8e749dbb08841a74edb8cf61912754c5e71d513b661a8817106953b5e03f80269dab19bc2b04ed38266044a768c2a9069d28be2e08a2e9d9f14ec3348b029d9b19343594ecb8e0e204a764c0ff00e53b1e2d5824e9d8b0a7c19e4ec3827204623b5c76b0c493b06033846c9d7f0aa416d4e8586b23a12122c2450b593af609a81129d77070c75cc5cd0aa535460ad8d509d6f173c1b286c69d6b17bc2d64eb388e2123a758c21506953abe15486449d5b086c1a74eab842a3692754c3c708653a9e3228675872e0ec22f2c6750bca1b4a752c65316053a8e6db86b09d43069c0e24e9f8f6e207274ec6b11d37381c19e4e998b76131432784710756123c2088e978f421ed274ac4f10d7d3a4e278852a9d23172c32d86be9d1f0d741bd4e8d90022092745c65507e21a62744c13702253a1e10285789d0b08541a74e8386aa0d3a740cd491cff08041994e7d8dfe1d540e94e7b84360d2a73cc29b067939de0d888229a9f16ec6a74e7583860b62739c5c10d6139c61d584c508e2193c2474e6f821239b639486f29cd70d74734c4f10d85399e04380a89ccb165c35f4e638bda398633686d29cbf17b46f64e5d8bda1b6272dc5491cb3123c72bc7b70fc5395627786be9ca716fc3584e1188063842728cdb30d6138a620184eb09c1386e2f58dec9c2f080c0394e1189da13826fbc1fb039937be10185789bb7008c0894dd381d2044a6e7c0c300e5357e25c84b708fe044a6a9c47b09c1353e1d5854899ab19b461fc5eb0da510d62cf843494cf0e4c1e648238ca230fa40bc5e71bb51c4e015871290231a746bf480f8026386a406cbdf1c21202e3548d4e90131a746af48078cce37da402c6a91bdd1ffe3558d52885314ec21447f98c6a33523fbc6a71b9d1d1635587448fdf00f453347018a761c023efc6711c511f763518e168d6b1a7435a42e1826e0b823ecc6a71ba50b360fe82cc867f1a8c19f45498a72152207dc02d01f5155e29d8556836b00bc0da41b7805e06da0d9c02f03650eb601883ac812700ac04940958056025204bc02b012d042601e8108820f00f40834105807a0412050c03b0141028e01d80a283ab00fc0ea41d3807e074a1dfc041077d1d6e40b875a8f3b205c3ce47ad902e1f72383c8230e0d002e3f7800a8e9b1fbc3a6470f8fde1c3a3b1c7ef0ec51c663f787188f2f1fbc3d647958fde1e5a378c80b0de11d4e40587528e5b202c396472190161c823c5c80b0f291dae3c5876a8ec31e2c3b047058fb21c123dbc7d90f6d1e8e3ec87a28b1f1fe42c743918ff20e423eac7f90fed1d9e40687668f6720343d94791901a1f7a3c0c7810f211f0e3c087c28f5f1e043d747998f021e623b2c7d50ec91d563ea87548e9f1f543a7473590221cd2377c80f0ddd1f3e40787ce8ea3203c3a84625901218923c7c8070c491e3640286248e0f1ffc31243918f1a0e42382c78f0721015638380548dff1c1402a46fd8dfe0152379c6fd00a9002e379800a8de31bc40054e4f8ba6156629d855886771a8c19d43438d460d0a19ec6a306790d06351834089b71a8426d454b8a72152a2a6c5390a990e6602483989c470114711469b8d4e1a6a6fdc0431bf50ef635283bc869b1aac1a64e15842238526f9c6a71be537b63538dec9b4701146d14daf806a36ba073c6a901cd36963558da49b3707cc6cd4d8f83f2363a123c0cd048d078e02381e2879b01241e643cb80920f2a1e4c04907911b5e35386d68db31a9c36c46d38d4e1b4a36dc6a70db5352e3538d4a838f00dc0e344e58d521392271c6a909c50d46355835089d31aa427444e18d521382273c6a909cd1b0e35286c2835715140d5439f8a860e7a2b0c5410ac104560228114822f011408b411b808a046a08cc045023102a602180a8813f00cc04f4101806a0402089c0450225071601b81c4839b00dc0e641c9806e07220e5c03703950ec601c83b0876f00e41db43b580720ed21a5c6ab06950d3e355834e9acb1a746b245538a7e154a363c6a50d8d1b1635286c48d831a9436046bf8d4a1afa044c04301112c8e34e8b22920717244814df98d5237e21d9c0390765356601c8d588ddf1bbc005439b879a150c1cd86449c9b19140798e4684431694110821f0c8a392e23e847f004d392665d8d2b0a2634ba723c5a51c8d2dc660b8c15091a2dc2723c5a3011e371a722ccbb1c8734241c18cf4885317642ac4089818e10ac04443998852))) (q (q (ReplayFast.packedGroup 6 0x42e1948fec813b41042e7862b06ca1b0436e86e70dd2169481a86c70c8213bc823809d04a23d1481e816b05a203f4742810b0402391c29bc045008e3d3a100c25f04b63cfa085c10b06f60804602410b86f6042c60242e1821608064e2836b1361042e1b6836f1339027629f8543076e411c2d290350c7e1904315816f013a026c0c082391d0a0b7c824904b0a6e371c079810b04021a5417088bb118629164c3836d1335230e2878c169177293c53b836d16e114de29f8543076e017445d88c3116e22bc817900a8217042c315864105be14dc29f85411bde1a441f78a45205a293c5378a7714e229a43518371053e3764332864f08e63a32523cbfb0a262ff2522c53f0a860edc5248a4b148a402c523410b808a371c315864105be18cc2cd85a30a7e15047fa830f021637bc34882031b160fbc12f84372042298c53b850714b5412e315864105be169481a863f0a8215140238d9703c6371c079810b00e61a441f790211321412611c86931c31411e2d2824f0496060481e900c96c702bc5b150418b9e18ac1b286c70b4a41040bd824f2082033c2e783650c561b1c36086e9208e19040bb8d8705b5411e2d2817b208b09447a2824ea0872da40958bb6a0830d945d6503f84be391a81ec6410c561a4c16d503b881e02e404b5039823e0364082503784be2d7a5bbc12f024e2dda81ac03700660942819c0b5206301dc0494f458a7e15147a2502f8a3a3fda816cc0b0a263032815c031005e2f223a4c1a10e9140a62078712a04f02d405e8b4ca04b00b40188b72a00f401c5b4502385a23fb2810c5110a1e30ca80fcb770a262dd280ec60b1d0d406e05a80770126369e6d381989fdb14fc2a28feca03304840835017808200f45c650158c6618fc25d5013977230d42898c3aa0230eac613500f8b1a136a7fac6330c823fd2806c53f0a8a07fc0e44e5b8b760eac72d500b88960eac6105009984e123461e5007976240162468bb6a0070a4c30750018a7e15047438def1fd53ffe61e8c370a262eea7f3c0351fcd3ff61f38ff69ff714fc2a0805d00b615e27fccbb917fe0e0c5f54ff7819a11b27fac11106253fce06684649fe31d443794fef8a0e27727f6c1fd03913fae5dd8c0107062fba7f4c20506653f9e07180811b8d3f9629f85411fc701bc03685788dbf1b7c6f94fdf86ca196c3634dad82b20554013455f811a03bc0ae4305807a0c1462d455d8b2216641394305860a1964182855d0d1631e22aecdaf18b21234637830500823564639430b87260ed2182c03f18ca01046398b6716ca36b409c84af07c60c1408b80231efa157c1e64305808a0c2c182855d07353f6e20184389b5b3f6c630803f18ca01046398dad0aba00fc632804118e62d9c5b28ebd0046008407581e31fc201c41e64dad9fb6318409a803f18ca01046398b6716ca0c1c185830505fe36b47f081149fb701046398b6716ca3f7c7ed8fe1896612d43224fdf807e31947ef804118e60c140d4855d03c53f7e0fa81f718ce0e0c6344fdd8e7e1c7c07d4fdb807e31940208c731b1e0c2c17f86989fb307dc0f14f5b9b463d6c0894daf826636ba7ebc1a50389087e15a821f06953f560ff85528d131a2432245ff8c0a17fc2d64dcb8c86372a7e9c3ab1f4d3f463328dbc9f9f07f40e64efb8b8e0d5c77d4fcd8ce60c427e5c1b10ed5201e29d88069f9304d408a4fc79b66136a7e2ce731b8637227e1c2990cd61c1a7e0c27f17dd3efe09b81189f7b206c7ddc7d50be5372e27484091b953ee623d84b69f6f0f1c33d84b69f6b17341274fb39c1620b46de4fb186de36f27d7c5d31b913eb66de858706753eae13f82289b9316dc6e44fa98b120ce44004ea78bbe37b23c6c58f0f191dae7a082990ed5335633a83b1072612da162c6710aca15c434c82050a7e335436b8e3b1c620bec17082cd058a3a9c2a94fa78a9210447d2c7a30fc53e8e0ff81cc9f430fac1dc43cf879e0e127cfc6a70cf23e7615386448ff71e8c3fd4f9b84fe0e127ccc5d50b6a112c2f94f9784160cea7cac2790be93e4e0e18f918b9a092a3d6c7ad0fe53e3e0a18f8d81a2067a7c5c2ad01fa0b6a7c4c253049e06ec10b80269f0f19cc1948da09f0b04fc26b47e18aee1f840394f8381d603b47c0c68b0d061912086c021003604347944f7f857a06ca7bec0ed01d6191238dc7990e353dee2f4826e9dab3b542bc4631817a18c42284f79856a087c1a747578f321d5a2fec02b01721bca21dc6010bfa16b221ac43508751e063c087109eef034c2364f7580e201b426b4f738b663d0a7b8c5b31edf19343584f6d854e3cfa7b5c5970b56092a7b4c5cf1ecf1974363431583de00bc01e81230e050c3618a863706193cde0608f369ecb03bc3224f63834e07227b0c51709ad3d7e2a781c89ebb0c0417b86449eb70c14322474f8aa20ed2392c74f0e49299e1c98a670aca0ed27aac0751ea93d6649b87149e3303ec78c81069eab028c7aa87149eaf03740a881070e5a1cda7aac93701293d4e03b809302a21ccc3844f5180fe030405446cd9aaa11a43664f4f8c8218cc1894f4d8d463d2c2c7877b10521b327a5c6190c423d266de8f479ac60cea7a2c1fb03913d0e6e286b09e830a6418d82be9e7f19cc1874f3d819e361a79dc1211e5a037438b872d020d37d601c8df49e7315441dc4f3780fe) (ReplayFast.packedGroup 6 0x87410c8026a25b110c84b512b89263c3c07a8091030d44a632787ab1a9d3b26108835f1d91449e20484072146009c0dd82d89deb196477a4ec983863e4c34985710ae60a2476482d6a24b0dac7624fa59f4a3c3a3e7c7cf0a111e3e24787b70f1d448e23d8644a243176c3f3511f899a051a88eca35070d446e15980269a1f17bc20190c70432343a88cc4db0b1a0cfa888c5d72221445e2f784030b5944560a480e6a22719f40f083129caf395c2495111888617ca887c7ad0be50f3e1e78f96a21b3cdc0c4510b8cce2c0a884c0e30201441e07c82c0a20b0fec26d510384220e5629f85cd0b2a0e54773510184fe0e22124c0370066092287fc5ed06f2352a206c40d0bed3b9e83385948cbf197c77350fd8196027a0b3c16704a143ee0dd8250a1f30abc7824eab86a63aaa6f5c5d71bd543de27184e50c8616ac1a750f588e60fdc26d4395872a16b2879c395076d42161b99084a1e32874877c27f130543767ea90dd076143b61ca83b080ab01543d78450a1d713b407350d58dd24352874c13f0201439e2cf84e8a1cb16c47d787ad1e01430609c81149ef707847bd4d1784060a52687d0c109c1321668b8c85091a343a871c47309b543861ce8484a1bf09bc6fd82769c43011c71050dd87d63f5286dc5b70455436635084731001435e06282949fab154c7ea81c4a1ab1b8c50f50d386de3f42868c5c90c1d433e09b81149c0b17a47024da584363692866c6651aaa11a46de85871c05432e10c81db035537362dc86490a950ab632182ad1b9a13a2864c4ed218f430c6d684e309ca120c862c409004d430e240840709c1430631f85aca17f0aa474250bb842a092a37dc5b121761bec7cb50bd8baa09fc1cb46d98dc61b6285dc1b104163eaa85cc6b1102611a41b686651c06161c7514f499026161c7a450b7842217242d643c99a9a0f941e450b589da3542402c6c50b2e2012859c761103d3a8e7518dbc978f117c5e34f9785363e5a84ac00b0e7205423f0c5750fc13b763558edc902f150440b4d5b8d3e356a046c5a7011941162d990b2858f04f416342218d5608821cdc04907353d963328f649d67192c75950218b66425279dc0dd1e7528d606e8a349f5304840cc410d80c204322c5c58b1f513d2e2c18f4a9fa317547e8405387ae014a48bc045122d3fd60948ff49fbf02cc8224f7f824a40827aac0ad1ea9299e0f78f7e8a7b0fac53343918a7a0e42382c53d0e0908e606582389faf07fc7eb4f5f83fe3d7a7d9c13305f93db633b8eea9e57172c7ef46958b261a52791c3291ed9201e2ed88069e3b19f478e4a2f83f63c8a3f7c1371e551f662d98a2e885319842144701823e1fba2efc6610e010f7e2ef87d8860b00ec182430b87be0c2a75dc3e90765165632f8eba87330f841cc43bd8b2a0ef26cdc0371b353d961b88fb31b69356e29d8d5b1bb102367b2808d02b9428e15690a2a1673a8c7e850b185163bca857c3650d894276336909c9e9311a419d47818af616047a443b58cfa15821d6c3b5003e027a11cc1fb04720a5204bc5ef1ea1014e24c841d077d013e029804f012e1e041d650ad8b2e10e2855c4cb09713ce61f58f389faf15440e44d5d815a01d421185111fae357422850a98b4216ac21e50a78b22168412550a58ce2130260bc203182d022e046808b0b59428e1558026a143031c232509f8b7e0fdc2084917826a245a84ec6e11be53abe3558eaea1370aac1568ddea133055c0a98dc6a12f0fd4208509584fe39cc6e1cdc30bed424e25c86710ff212da848c5430a8218fc31984b7211f0f841e5506993ea279c2808a0084eb3cb406e906884db09d42d0826ca11b14ec2e987e6a11719543615089904a1ddc7625087837a06aa842c2af1cf515262d88548842f085c047508382a21ccc38e5081826e0bec089507f87620e4c1ca84329ecb03c47b2507d80ea02b404a507b871e416a83cc1a103a541de01883d90e053cee03c80af02423cec7ab84f71469411603c9044a0e700ac09090729b4f369c04a50758e061f042645073817a144401e90718e0641be3a18198a07b40f47a8506d87d20ec2835c07701721e9c8304253881e18c2124c2490b32094a834cd6d02093f767ee8198a0cf0fac1d8506587ca0f32050c07501410e4e1c983df0761418e1f484d6a0c302e42078094a0bf01dc04a505d8cee40ba82dc3d5077d28d60908a35020d41661028072a0af050c061819ea0ab165c21e505380ea02b405150519efa0452184c3030612191234dc6e10d35413e1f183c885fb038408a42f585fa0bd4322504d83fe362a825c88310fe01ca824c00f002a01ca823c00d002601ca6c6c39507690b4e1f7851d1b190b1e08082c705a61912042c083010a16b27ebc42301451d3e1f5874e83e707cc7eb5045883e028a801c5c92005410609c8f0aa07b10ac21785aca05f17ac36d502d8bde10ca7b4c36d04161b321cbc66506de0c6c6ab8dbc86c30d847b44263872e0eda12bc25704c616b2810c49f020d402e0668085013d3fd606d82bd01f53a3601281c89b2f048406e8a35020936060748e22836f079c0d081b6982f034c6c04bfb87de119a5cdc3e707612dc603c80a094c70dfc6024a5b9b2e096418881e2949f2f8c1c18bf494972d342898b4e9493021c6e348c3815e3cea45dcb9d0a262e6a34ac5a52089)) (q (ReplayFast.packedGroup 6 0xebc66a4eb181b2047c89f4e6d9cda041a685c3571a150d6e1ad8eb09d070d748424e7b8286067a707c3771cf50c9e15380ff064e0b6a702c5cf013a3bba6d2c3e907711fb63f690969b2b196c2e585529aff00e401b85529a170ddc6d24cdd8fea17da001c6eb000532f60de90ca834b084477890df1ea206941264c8d82b63b92628c11108fe03ca3e9c69d06d60a7c3358d7e8fa30ab43a5c5a30c890c8614f864b0641000e371800314391c2633886590552088449c42fd874e0bf2156c2ab055911268518644869b04bc80d42fd88921042001c6e30006275a0a6c659054e0ca47c382dd01fe0bf2001c0030e121b8c86a814d06d2220c43f836b13620d344fa864b0b661ac440d87ab10321d2c4cd829b0ee628642b28d4f14250d3627680e71aa643242d1834c8ee7192c34e85088e97000c38486e306d626c443f888306d2053479181db21911c260a684ed21aa192c2d980030d62204c23488190dc61a74384899b053639e40a480e7226627d4238910b1022286433583c913611c260a684ed21aa192c2d980030d62204c23486e30ee60cd41bd89b11a3e241c1af89828a1311c488543c9a1860f221ffc5890c420cea190c471229d053686a86e30c9616cc00186b11026206c34e814d1402275c3e283f721ea0cdc894908d0507284c0dac565143105363718a0118a2435432585b300061ac440f86f9102611a43e288190f66206c3ea87a10dc6142c239913b223222044cd814d02960a6c7cb833b0b0e163410689d70e120c8432585b30d62220440c87b308e644ec3b3881b0faa1a74140828307fe284c2b28a19221614242f987d10fa611243a58703036a0c8c15f4321870a0e242fb914306420c8c89847098b66110c6f5909f082a0a0c1d180930ddf1bbc3844c5198a21dce15d82e321aa192c2d980030d62207c37c881b0ebe1eac371850b191a260c878820b05e20e2411587730451323619482a706be39d477a8a1313ae06b47744c51a1aa1b8c001864b0b661ac440c89b1053e206c34e8a0113ae11cc7678a1907fe297a575cf41070a06b413c824c8d13132c3388f34869b19cc35482b103b6203479f847b0d11000e00186e31389000e1a68002952f0774702434d86d220541a64a8b806600d40c4434d8dc6275c371834d21aa16cc32586b11032204c3e28a8b152e3c42562c6571fa92a5e86a86e30c9616cc35888130f8a052487a8a0095171d9c1b4864b0d3a280410d847321ea3b8c0a483511362260c4cd82971d9e3d0450c81b114bf1594509434d86d243542d9864b069a052450086b110261f1487a89d692730aa474140038dc6000c4e242ef8756425a001c0030dc60bbc49c915515ad24e649c82ef0006435432586e314be13b48a94a5f947a0bc452f8a8a9273451c17780030dc62b5a177c00321aa192c371893905de2a5c15786730b661ac440f86f91e2242141b991551e1a0d540b48c8d070a29b415e831919ba07cc1874a9784fe455451e42efa1aa192c37185b30d62207c37c90ef14be0e14545815b09da1394201899b0636289454b85d705dd2a2e54e831b14d9297e10d82a906aa0d3c0ad8a009273239400190d50c9616cc358881f0df220643b3881b0f561b8c1ac9147153a24e4536831b1e820e140d68279214e3dac6ca8a5e927324e449d8ec914bf353c58e4a338faa42d2001c6e3000627121ffc7ab0c96353a001c00314be43543718aeb055e19cc32585b30d6211cc40987c510361f5487a84db220a16141ff8f0d1e2242141b9816302d205b47078bdf191a314409380b5012a1c2454480a318da17d413f8281197a228c4528a330e26342c05283d119c9297e00188e5855e0dcc782474187b641d2001c0030dc6275a001d0d50c9616cc35888190f6611cc89d881f0df2204c3e2881b0faa1e84371850b21ea23941c28389228604b40cc873d0e821ccc00185fb089218f418f89b091cb192c2d986b110261f1487a814907ee20643d9847322761d9c40d87d50f421eac34e827904fe0a041418d4f15163e4484f84150be60e9c81885d70e1a297c4728359114a289431e831b0532441a52fd15d14bd2a2e545915915860a64767856515893e46221827f04f2204c3e290f50292206c3d5864b22b623941ac898291cb192c4c188130f8a43d40a4821b069e0adc14b8f7904923e4418d88e5152e455c5514f9190321d9c15f81ad1f22284a8add15b22bb0d641aa8a229f6b0d647da515b8886353c52f915991e623dc5288a291d922b0a52fcf791d5a0aa415b88c71446232452f8a7922af377c2f78d94a2570eac895515586e620528a9d14702b643dc5488a3106aa0bc418d8a58a2a3381c739514f8cd620428a6c31b0581158602380490ac1452e2d5824ca2931cd40a7510588e644128a3c359228145161fb8414a16b16146e44aeb82923c42228caeb08a13fc60d2831295072a042218a829f370d5485a47d78cee3ee2178ce730fae3e6a177c44320410a86276914483ab0bbc17882a1007e3fc40ea514582b6039a8a1c44d016a17dc2c28414a28313b40ad90f695e72bcc0cc4da780ee02d46d34cbd86fa0e0c65e513f9e36041289ec0db01f53f7606d81271fb944ee0168031092544e614b8350a26f175c2fa477383de04b405a8772a21714ec88551358562432a899c40309c944c62249070a25f) (ReplayFast.packedGroup 6 0x47ca912cfb31e0d47ce50e91f313e2141c4f1481593820ddc40a522382b647ce2769132902b270440a815b244120568f99223102a281a911c4fb13e147ce4f1902f080618d48f94ed381c23b4a3f6c20b0fd91e3e327878ea443456c2cf9152a31711ec8c54ea586da3e5a408c5eb08791d2e1f083cc8d6f0a6c32686b68c2f185c35844498cb21aa42d18409089113a6354874b09d11f4632c86a908f619dc3e8915a8cbb11c433186248c4318d4369461f83be0ed230cc3630cb9184e2398ea48833187c30986190c422042169c0cd05a5104e20c857f0825487e6ea87a91e2548763d58f00a437192485c4f4784160db43bac7752436185c7a3521b9b7a18443ba521986e23f4290bc5c7230548560ff81c6a427171c3605211844e2cfa907c081004d448e35491228c2b188c30d861523270db47a4c78123263d24358520d8cb200dc01a82dca4173a7c4cf47ed8a721fb20d9c0050365381e3ee8e07106148261f283caa163172485852078b2210ca900d2011a9d48162768d529d670db47514e9f8756375474f8eb2a40713fc55752018f5237528ffc0a5086947f611680b7045147ee0f78dcca3f3052477251f7878610ca790c4c51e4108962c68224a3eb0dbc6ec89be9e3b46741e38ea91e3a04446ef44318b5610c413b51f382b613a28f8c83110321ecc40d87a108e60eac84f850d091d1b963728df28fdb0eac2dd87eca3db11c48f651ef88e60eac2494f1b81b2047c78d51ed898a123a3f6c4410fd93e961d58fa51e2523e634f829f11f236d28f5c44d083202dc2fb51e99a9e1ea4358512b88e644aa8a1c6652285479e0a491e2a3cb16cc35c51e3a1ea36cc6ea455b808200fc2ad4495805a00c424a51e186da36f46dbcdb71df908961128416a3bf0f8c1e651dd819e0a528edc0e9010e057282cc3ef20b146ee37491ba9cab171c37386551ca9476633686dd187d37ae13f8deaa3af0a6432988009f6319947d846db8cda1b6a3a4c1e70e91475608c81130ce23df28e9c6550d7d47466808c83091a33ea686c3811a19473e06582948fff353c1d58fa48fd71ffc27787eaa39b002c39c814ea32f35940d8919710313ad610d8eb4a39737343d48830a3930f6c1ee909ea2a345444834f9384220a2c1af8f92a38f0fdc2c751c58eee241a8e1c4790fa546ce3bb86f51c061604358516d8c8245b26f4c6ab1bd1445e3549116821b01640864b258d522c92789c64f1e25156e330855a9a9f193c6a74f018b7a3c023ffc4ef06ba056c1a7862f23661ffa162c6570589249e2de8f010362249a8e0c5bb212d46fe1f68464a15f173c85751bd8da6364436b51b180de46c28dcc363237146ee2788e90a37313c432e4e979d2e105a584c47308e22c228dbc5cb1afd425e1d59096a36b206c3d090968fdb0fd43f650978882425a8d9c5970d8d46c60338466a35f175c22285f2a35b174c2f94d9f8d4e19dc32284c11b3e04e47be8112a3571b947534f19823e036478c4deb8b6a37aa74dce9b0d65467633d919c8d8b13c436251a9888a17da8d3c44b0b6a17da8d2c5d50be52b962228ae49dbf178476f4f959f2a3e4a361c40309d1197632e86c2a34711142258acc9c0b1a94702480589d620128d0c2110bc60a2c137519f8bde09ba8cec3c70981466e2078da69ccb138c272862d1cc9450e14f8371228508ee1088270845f08bc11d85ac8f1f14e41d5878ea33317542ee89e2822f04cc08b51938f023a8a76dc4730af938162f78e04964b150476d4adb964a0eac56d5191a3221afa798c01523251ade35b833a8b07110c6a2457d9e6215f42c18ea2a32f1d9c15f51958b661ac28c9c05902010e7e1e1839e9db711ec76d51918c5a13828c7c20b1ec92a5e10c8a96a08b1754822500fa316359a1a1d00f0685463610586b51c0e0cea87bc35d21ed462e33d83c71f6e36042604f318d3a2004581882510323cc28c4cd9b0625461e3ae8e4085870a6c1614f6786c63d9a3c6c69f0a7617643c6518588d21f6a8c1c65d06c61b028c0c7771f2d457e8af86b4a2ff1684127517d8b9209328bdc1db061d45e6321911b080e13a28bbc8190f661242798cf310d61431686190c509c13eb66aa84691f5945d62c3833ea2e7056420484e8a2e3076c86f51218a7644822adc5d90ab53dbe28189ea9d970a6c7658f6ea2df030c054516d8c5614fc6cd82d8a2d7056c742516981622dc288dc2b12235459e2d58407081240d4013516589de0d828b1c6770c8945867b48758a2bf381c3ee4c85807200d464247e987ce10ca1ffc77707fe1fa28aec4e102e213a287bc15b09de43da8adc47b09d145660ad8d6685bf00dc01a82dea2af13bc6b5515588d23e5a8a9c6770db5356e2ec8d5a9dd319ec76e4e578b76395c774514f9922351c2468d3a8c4b1a7c31251438f0242e289fc5b71b753dae35187771ed53bbe6fc8eef09cd44c60ad8f109fdf3fbc4f550f18baa16cc7514f4ba1e226ea312c5890c4a2c0c70588271f5916262c48f4aa25f43644124b07960e300a878c36d1415435650589f70a0a27726f4c5e31bd1432e6978d25091a322a85bc5e3216d42d631684c0a14f12ec25c847d07953e466638d190706340a3f5c15b0fd53dae1ff88009de311c43e94eef8902120c89785ac9c1f0aa41aa8e0e9dcf0f9c1dc4ec987562aea1d7c5951dce)))) (q (q (ReplayFast.packedGroup 6 0xccc3f08e1f11c6257448188a31df619a424388f28a6f15d434982cd0b3618fc10285930c1e11842d28b0d1b3a1504035854503c609bc1388c1d241218cc3158061066238c40a087df201a14dc486837b0b4a1904733834e921b16942cd82711e6e166c2d2826f1d2a0d9c1a3818909da41a229bc5a50b362c342c98942859b1a4c2a0806b0a8a08140f186330b4a14fc2c9862b0a6e25144a48b2915420b344869233066238c48068a77127e28fc145894392ca092a486c59b0b4a164c1478271018e183a166c53724a608145978693059a28fc14a8fc0859b08140358fe506660aec29b8541165a2cbc2e9853f1d0e0fbc1e892531652251c4a186930d2e15140f18223013a2cc461e8bdd186e243405f8d87177604bc3a48c11059a2f42486c6491ee5235629f854107de407229bc5a50b3615040358545040a078c29b88d50c1609c40638d870d261a5c61e850f1775235629b86930d2e3ffc79e8ee28a6f1a4c34b85410a7e3a1c92983ef1b0e3ffa085cf01230a3e5a035c5450a7e01ac04e8a4f0c561b9c2bb81c70c662d0446a85371e9e3a2c34c81390766182c085828f2465042e320853f006648344a988a3118e06c4085890c91ab2d0446a8329063209e4315806b0b26293c37386c10d7e14fc30586971d2a05f41ae8fff157e2ca461c8a7691ab293c315806b0dce15dc04e86331146229c30585750d2e23547ff8e95147d2d060358a4f0c561b9c2c986bf0d8215d41d9818302fa3fac34b832c865714fc2a2924482172f2c5a0840f179101ae0358a4f02163934349857506520cac09e81012092032c6e74e4da4863932771c59b0b261a4c3074e4d80d6381e34b86930659373e035810b0066293c2cd85a50b26183c0668b0d19c92d165a38c07081e302a196d00916f5042e5a2806b149e14fc2c9810b06560ca41968dcf1c0e088c1b38bc50aea030c70f81b11191381e527806b168a042c1948dcf0b4a164c927806b149e164c45380c29b9f16942c9828f049a0d9c3498c10968b293c319864106e63c445ef8b452132240c4514b458c6619041b98bdf1e2201ac2d2853f1e1a3b8c84c8fed118e254c0d88bce81870cb434987e08133229c451909880d701ac0619249013229fe0c28ff881330264320862b00d6030c5f082dd0b4a164c1268983168a29fc5e08b6d057a266a5f0d24903063fe253fc38324222e924b2c63f0b4a19042c985450a8609340bf809b02da3c9a061ca4f0186293c14580990a6e1904315896506ce483416e816901fa05fc92a49658a6e169429f83731e223b8c84c8965118e254c486864d0b7247a2035c099149e01ac1458a7f17c2058c7884be18c8218ac1b3817505b929fe527806b01871824608406b8a6e293c5f08a4f0dd614dc319864101860c4409a819f00d601a402f8dce8187293c37590030186164c04c85a5049618ac32082d90a6e0da41838a7f04d2381c71388c69c0f381c0bb8c0e9c0f18ac32086330c7e18e4726817b181d29fe315864105b214fc0a4815f1c32288c53c88c714fe381c84c8a50818718cc2cd85a50c820c4c09a819f018609c2801c0990b4a19042c9862b200605e40ba8163049a0b741a88366a007169432085930c5605e40ba824d05ba0dcc1b34be18c6618ac5f081430d312f862cd85930c1e03443f04b4597c22f0c1138b44813314fc2a2900d242a02641af862b064d026652786330c56400c34c86090a7e151490a8575201a00dc29b864106be0b6c07e8098a007496452780370a6e18cc2cd853f0b26151431585750aee485434890030c1e01cc7188f4ea4b3293c303925924b714947c746078c6618ac3038698a4b3293c30586071fd5389629f8545006e07ec71281c6838315042a184af079902666e385930a863e2404c81c0972b2e544185257a1320d3a7a7c6330c820c4412c8f4ea4ab492c723524f8516093276ac1ff209a0fc476a4df98a8a150c6fc4aff8ba6175c57f4a4f949e14fc2a08e8707d61a4c34b8c3d184e30442468c4103062dea74ac5930c563a5291dc29b057d43be14d8706a0032db42468be4949f18cc3158fe524a6293c34c83f121de067c8004bef97a22fbc1138b52a1df15042a186330c561a64265906507e243bc91d851b200148ee2cd85a30c7e13842199068a1df18cc315869907e214948004a4f80061bb487786bb249e293c9298fe5033e2eb2877d24f2476027450e90ef17d5494e29f854124a301ac0348578a41315042a19208a49f150429f86330c56080c6f7806b07e20a5434c809d247537e66d68df8a49b14fc509524b8c66190412f825b061d49265278baca48f14fc2a28237248b07ec0e34c398536194410581b11c8230e415f52438a7e150c1db52419f16026c6e3523f8d320fc46f74a4981d229226e7c59b0b4a373a91ec3f10af148ee00186ec9c3b179c1e383b499530fb470e4ca5994a32a41138c4aa473331c2888d44a46f331c6a385131a8942b62c890ac8f13446c3c452358dc61b4a919c5750aee01ca82ac59120a948c663b84251a7d4296024804508f64292917c67708f648b2408c403102148a602e805909ad413601b904ca3e719941b788fe902b270440a91f3054248a2916c04500921302915c64b1212378c4ab5229943a281c27f915913c547ce40a8a1d23e6489e4f884fd140d47ce40a89c102b6) (q (ReplayFast.packedGroup 6 0x1e5c07a85410a860f2c0e0841b184614342298c25064a299c0498bc916920b940bd818524910c9601d8b5f007e2f5c13f825b17c9071e1e883dd07aa0c94611400782322fe409480f50c8218ac4868b9901b6001c15d82dd01f60b9438e8be51512071c8b48b5e838f046407a86410c56001c16e82e517ca0b6c5fc853f0a8a031c1c18bb1184e14a40cf835f00da071a003c11917f2001c5d88487000e2ec408c8bf911a221fc5af48d186fe097c60a487f800e2ec44868b9901b604645fc812912aa03ec38e8a89015e2dc2003c11917f20344468800717ae25147a7813510fe067a468c95f179224345cc80db02322fe4094895501f61c8c3878be511a22d24113895c92bf24345cc80db02322fe4094895501f61c8c38780f50a7e151417281cb17ca088c4ae8b490486301a4aec077016e024a4aac11917f2250e15e900d179124363a48c0691e709341b3487f8a52309a3a2c0db0e891dc611e8f368e9305c46124727984202e405e88f2865702b405041198d26309a003cc27000e047409681311762308c2938e0c800f0464393874903d600fc29f85450ee20cac5178223169200ac37e86f3126e1d440e9800701251dc601f8bc92056068473e47278e4e0b8c1738ed317151d2629f854107a21f84613472786320b945b98bc9057a04a4812803f0232309c39387490446231a393c53f0a820f443f043258382307a172c6410c56491c16d8f44823307ac028804d10fe2f240d0890d17ca250c1928bb10ea20ecc0e98b8b05c60b944ae8135182a03840748e0d16e62e642858119092e3fd439387c30992308c12f852516be02cc6104325864a2d7c05680b3169230843b8895492bb0b8c1738ebd171525564a18bb10156309c294860d1a92067a3b8c23d180d0c964a18bb10ee221fc5e4804d03d6097c60a82e5064a301c15e817516e5250e1bf80af206e305243fc87f17ca243605d80b711e72ec45a488d182f2301a43fd247180d1f8610186090af11d1609380fa890f0e0c5f243b383d60b9c0e9434b815e02ec5ad42cd94c62fd204ccb8501c22db2035c06b11460ecc1b4859b0b4a09dc3a28099090e0b34320834b10fe266c1a8831b14922e1c1748bd28e8b166c2d28e2081330ecc1b4806b0b3616942a087451b0a09bc1958eab090e0ecc1b5853f1586026456486490b7215044df827905162b1c2e98f428e8b0b34320862b05ba121c1d9836900d6166c2d28745008e2514139893f06a20d2a3a2c2cd0c8218ac16e848707660da42cd85a504de09dc021893f0e8a0d2e1b589c481330274468834b06c6266c2a2809d0a7e072c46888f30b4a19041d9836906a2121c166924d0fc20262479c487059a14fc56187e114510d2e24383b306d20b342d286410a7e15141a58ac3145223cc0e587e114a123ce2cd85a50c8218ac8b682d9065609ba468c3b306d6121e03589b0876701ac1d984870c5614fc55182cd0c661a6475d8c2707562a42243c06b0a820ecc552853f1546234455485b91062206c3ea848704f218244798aa6890f16942c9806b0a7e0ecc55188d11552121c418881b0f5637340d6890d049a0b340bc8a7e921b01ac29f83b31546234455484871062206c3d58dcd035a0b34320862b144a231c7808a4d05ba05d45f048d1890e01ac1d9853f1546151404e8a25242a231c48688d11781243604e83b300d6289413f86e7154d231e3048536890f01ac1d9853f15460b3432085450c56231c554809d144a485416c8486918f01ac2a08aa50a7e2a8c32491cb035a231c13c8609154e23de2e98f7291a306c41b18a4c918f01ac29f8aa3059a169432085930c56092c16c8a25090f234452643b3890e0ecc463890d128625541459247059a1904315836705ba05a40bf80fd241a14fc60d88f7207d255616689538c6614fc2a0862b247d25162a0854503ea078a4a1c003121a0ecc30486ec91ef25544b488f7114e19248a8490d80d624341bd88c7918e121c1aa899a918f231c15d900d090e0b3429f835906362f0c4c181b1142524fe01a85450a86021c0718026921b166c2d288a304dd231e18d82cd00d60dec5fb43b3890e0d8c16683b317ee121c0358e8e8a6f494c68b43b3890e15041d98537063629ea29bc5930c561afc04e831b06ba14da1d9c4870d760b34319853f063629e474583b320222962451c5410a8a07e40f14487890e301229bca511446241c373877b14fa1f547d74487859a2fd429b890d1146389c24348a380d60b344518bf50a6e231c24348a38c822fd42a0862b11452436035837a8a6f0114023853691e7174c2fa48e38c824834315924091ab0dec13b48a385b20b6c6c28ed30a6d1f8618d81b1178514de5c482e717a910de2a085451fb10b465a48b4f091a2cea166c06b0a7e150410286970d260b3421b8ffb1fca3a1c9298df507de0ccc3f0853705a2228c320862b0302362429a48a38b4a164c1288295186e309c5a98bef081e28c23f0c437040a3f940358333059e14da3efd00117d114de21b8ffb24a608147f28df51c0d121e2d2864124ad10de3498697090e235429b86330b36168c31f8541008a010c024895f086e12f448e8c2f125114de29b853f0d261a5c2a183b7065914de2438575040a0a3c6ce44878a7e15d434982cd0b3608142c9860f08c216945868d9d0d2e01ac2a08537178e) (ReplayFast.packedGroup 6 0x10a2548c5d51b91218601b803910c11ea66b287a91ac12a2e031806100be01940084a7f801a0dbc2e0864d0d5e252a53dc9510ade2582533c037007220d42b785530b9a2272531c5d51b9229666e090d294a322742b3889a949f0dbc8224835906a2262524c0111c7122ae1ae88aa90df0d8c16b4865807a39ba427cf11055e37940f0867d101921062258fbc906b240c4a7415d8b5e16e42d98d7f129d003e14d8e9c801b213c006866d1dd62102006c5ed001a398c87f88650db60da40ae8061001e044c348883490cf05c46b348658dba21da429c64b1de100360068e6282bb20ec1908852801b1b74030805f0dc6067c336800f001a3bac0ae84f31515218632b8eb8909f018402f806300ca412a424c3571b6120d633b8f348fbf23a451188ee897b235c51188de81430d4c6d8407580ea02b425e80a08ee3193c72d44bb8dce474a1e6c1e10d2e0c321cdd1871e01004625d807321fe41241cd904b0d3e20d42f78403109e045442984fd0cc611c4430884910ce219400887df0ee1004600883cd086611642bc47df8a721f7c33e81e11a9e1f6c383829705360c5c1b9884090cf17bc437856510cd21be51188770b7e00442aa85d9079a10cc21f845910de3ef46ea484fa2ae21dc6f288670bb219846b38d6b109e4784420484fa10a0dcc1a48ed8906b213c283885308f613fc430883510ee13ac2708597149920d627f88610a0e214c15084ff10c2141c4298849108243ac0a492050b46243441a836d1491293637491d294930a6c32985bf1d39243633f8659054e448a42dc3ab1ac10e6e48690ff097601cc42d839b209621dc282884f14922104788814923c62122524cde510ce176433091e110ed28c62d986ae921b43fc25d807310b60e6c8258505109e12ec0398e8310b6379487f904b10ce210423987df121928961b68dd89447196c8db490d86da24323bfc77f1f2d250e1b282110b9e40d2486c6610c4a0a6c3b847df8ca61dc64738834897743fc25d904a8c73011c02185ab0b3e09da25dc4bb0c721c9642b850710a118e602480450cfe130423d88510a0a217a25dc049008601146bd84030976217c27c90ab10c512ee42b84518a06217a1cdd04b10b6140c429432da0fa107c22842db818e0f84216846685a3299c3928ff482c316ec7e940b180020e84196404d809a0264058817303022ee2058c04d013202c40b0890c8163013404c863f0c8203cc16882db16b202cc058839b17690b6e026817b02f2303a081cbb702062da2168c0330a8a150c16d4103891a0002026c09900020e8402680b705a2040c5d48beb02ee1f7a081c87f05a2040c02680b9013202ac0008bb51866067c09d848d16e90b46168804d017202645da81430206250a168c0ab020639ec02680b701320e6a081c04d0132040c16885250a2e2ee2168c0b901322ed42938c36820718cc31f84bb009a040c05b809905a20e6e43f8ba885a314a428f8c408207013405c8b8f05a230ca026c04d1696040c04c8b3f0736149c5a9439b8c6618fc2a0854309764192168c49d000214fc4f683ab1391040e04c8b3f020601345a58099167e02ac319863f05a239ec25d42d180020e8431986410c721504315839b07c60b42026cb3d000218cc31f83bb071e1dc459d80d9094613045118a2514622ce4212804c9463128c000838f0156399c20d804c944b128c000838f0c6618fc320862b09d201344f584f713d1288e2518b3b01b200041c78099167e0e84026841d169a149416849438156067a3b8c099167e040e0bb8b5081330264081887f204d040e05e81030132250c3b88c0a820721fc04c404d809a014408149658a82150c847487f87de21fa081c103020d0d2e1c783be82071cbc3ca83be813302ec05e863f0c820d2c4b28be7008601fc0198dc70132040c5f5816f030203ca04ccb850382190431586330c7e13a4021803300fe371c04c80f500020e843ef8beb0a2e3cdc04e84f2886f255421b901685f314fc2a082f892d308146fa42f98c0e15e20fbc59b0b4a15042a281f703c6364c17c80d31629259605d80b51685257e097812117212556020803f17b125160968bfc928702f45b1493f84be0b323f0c53f0a821f82486c16d1759234620d84ff21a921fe29f85410c1637ba21bc2ff086d000692180008e9716e432486ae8e9330b42518b928e4f1c9c24c849d17191c9e61584a317211c7609a8f0a8383011407481c0897b3d640494487820e1cc43e184c8879702d451a43258c6618fc022804909790b6e0218ed6838f0fb426b40018002309208cc043127d001e2a085430e9500060008b730306301a002c93720610006000811917f203d40f881ef17ca0b945e44001800e04645fc812900022e2c06c81c716920b6c07d872700090b6e08c8bf90a7e151415d82bd1792301c12181ca838f00045c580d9000e308408c8bf9025202e400280fb0576250a002c0d9007a308408c8bf9025200b42a085430e3a1c8c394870307a20f5460f83cd092e042417182e711462f5a000c11917f20004391800517923fd44868b98838315142a18033241d001608c8bf90252000439180f50c8218ac80682bb05b603ec06d8749173100060038727000e30840e3811917f204a401687030082307c1f2802d000e30840e3811917f204a43818041183e0014000874d0e1e))) (q (q (ReplayFast.packedGroup 6 0x80c57445ff81b203ea041c0cd21fa402c14a80830bfd220e207857e90ef32ec1bf8d08862f198c8c9430f862e0c3c07690ce90c3010c024843510c121be00981888d8f1954363401380ae004c1b2809e90c3220c42884ff10c521262e58f669077159c6c2482386061912168c1a105a10b7632c82dc901f106c46890d509ee2802401c00d20b11f7e2518a348dff00ac05c86fe8f530f6401880bd025a1bf23bec00d182e182c6a445d18a0e27a22bfc0b520bd12f6043880e87370a6c328820b0736249c1be810a87530ea465f837d19650ea61c18d0c85bf0494083427d843a029c047427b86ae35ca124c77d1c161f3440f84db0afe1ae2112c00d1c2d07560068c1682bb00340228e2c8143192c72890e280cb19b43718c3e80c73e5c0d88469104501863288eec80bf19543748e688073290c0cc40378d9a1d6201ac35d0067171c32a86e70d8100a61d587a8801b003401c803311ce00a4481859500be00d446f896112a2434c41487ab1a9e242a01ac0330052028448188e70cb20034325815d006a23b485c88dc806b00a4019800d11ce028446580390b2a47944098d5521a6235c1af8035006e092416b827906322e5202fc9430053018401988e7001a00a4327864b097a017c3ef8849055229ec906831904f5017e019800d11ce12f41b7918f219a17542ec87f115420892014c03311ce003413e82a91196018413e803305520b7c014800d0752017c031918f0b1223b2031c03311ce19640ea88dd0dce484a02fc05f00c209f401982a905be288c03180650be215e202fc06104fa00cc154802900be00d401b80630ace0a542e8827f1006075467a869305ad200e16f8033001a00d401b827b063221ba2e8c0330ace1554473800d0ba2463c46e43a98066239c00685d50bb217441d488dd0ace23622e8c2a911da159c47543a9801a19942ee85d5052e00cc15482df0cba189423985d10ace0ea449145d1801a17642ea803312ae162637392168753190c47385671232403c49942df805200cc473800d11be23bc8c785d50bb225842b3895884fb018401480330cb2003416f81d50cca0dbc704836311de082c2c4918f053e23e42ec865d08e625644928b25126909ee1b7827f1aae434a0eac03311ce0d8c46f4029805200cc473883a805300341b79151208a00a440a85c10d5e00cc2b38c8d137d00a601485c10066239c00688d306de411435789330ace24c2014ce7310361f943ea81d50b8200cc473800d0052235c1b790450d5e08964a5894e83ab00cc32c8037007215bc2e840299ce6204c006881b0faa1e8401988e70052075454888dc83ab00cc473800d0a72170434f8567119e23641d5921f07ee176411287e68053003428184731ce6207c37c88130f8a20643b787b30b8200cc15d80290cca0dbc7518edb09f21abc2c2829709b6483418c8385070e09f413d8fdd092612441d4812f03aa00f483a40618066239c32c800d110e0dbc030889f0c9641144548a6680c3003401988e7110e199434f86ad1446212444c888b0a72193c14f806110c222742d890d31052209c41287a1160643642388895112635ac4478891075644b2030c8ab001a13e427888968067003401985390c9e200c44d806110ee221444f8a8b110e19941b7829909de225486c882521a6376452848ab89de225243bc061128621da030c80300c200ca454c74b14a1226e0198803113601862dc864f24021ac44098d55111e0034030805f00c60194481890921a6004446745f58baa17d244dc803113621dc4a1806100be018c0328011100601840318333110e0c6c64286911a31226e442894311892186481889f0977171c25d480380c2017c0318065002200cc40188610362193c29c806100c60ccc44d88cf006e00e41d5921f19c21b9c46f489b801a1a7c01a80370072226a430c803006606c4430864f0a72003434f806100be00d401b803900c60194008833311ba226e332831b0ed632042448cd290c3088c00686c900be00d401b803900c617c413f829519a2332c6648c7f091a333c66686bb0a321bb2401c2230066017c0318803118a218414a88c104fe22b4460805f007201941d58cfb0dd222d4236844b19f12186030805f00c601940088803118a195437385c70d8200344548567117a17648c788aa900700cc006880311822a2c454836f0e9630c2401c64f10060032019c00d006622e4511856f10c223144608885106b192c401c5d51f8900ce019889b113220d4401894312a1200e006806100be018c0328f711026355486988029137194c006806100be018c0328a230cae15944308a671136227c5248a308067003453f8033144629ec85e8a8b11bd00ce00680330fe61ddc7528a7f12a219544748905127a1ba4735490594fe254400680330fe61ddc75288e9120a43dc496490589f20032019ca7f1542241453f8aa112a22a8c006806100be018c03285c3006612ec277892f09f213c449e4aa38b5e171c48280338446003402f80330072018c14a894f0baa09fc2fb844b127a1ba467d840f18992a860068a23152229ea53fc0370072359440d87e50faa29fc55086570ba317442a94aa194fe359440d87d5001a2a444a74a7f80c2017c03180650ade29fc401c01111ad17462cc85910d5a088c006805f00c60a542e88565152248ac4ab83691006) (ReplayFast.packedGroup 6 0xaf466c4d61831208f40c54d578b663ef47b84d5186fe346a68bccd11399345605e803d024241dc8374d0f84fe25e2679ccf31a0d1b3e35386cf068a1912686c27f00e933ce1c18cf299f308f48e783670bda07d410d837704ed332e05e8cca818b010c0624cf7993a31344418cfa99cb411c04f4cd79b223c92669c8df1af533462258445138d333e0578a34999b010c0608072999702bc63b45fb8336067403945f98bf615ec2fc4cc999de32ac1bf8cf69967029406a45e98bd21582654cd150706330a643c7f71d85042606c81089047031c62847a98e3e1ea238dc3d920d51bce4118112883f107c7ef871b0695025605c86f30c7a2a2438690530882025263fc0251fa9208e2558822833f067c63ec4f118fd1b4e6a28c57081e34ea0cfc6dd18fa0504369819f0c3201a43fb83328da71b74336865502fa1b4c3604c85884610746394c819d22369263ecc7d18ff1b7433686550d7e1b4e2c886d298fb1b7432a866d0d323a2c0be86c1184a16446f648d391a633d2628c3e708d9185e10585c10c2e0cea624c5b51f7519f632c85410cfa3e72623c64d1bc530fe297852b1873050406888029863084429f85cd0b591dd6105877496e317645b84a438086290a5fdc0cd07ce11921a6c51306991e663cc871084bb034c3058bfa845f09741f585511b3636341174c2781b24062612c14309ad2b1634e8eca862f0a6c3268316834f14fc2a98ac50042069c799475d836239043ae8f12984709e42fa4c2189d639920d4c1a903c5307e2c986be80c7170c03140c5818a01ca603cbf9180e282a60dcc1b189202f46234c1b817202d463e430d808a011c1864be1808e07e403942b9857243741d88be08fd334947738d2a86170c2c3f483b8982f193c6b890f49753142c5d4445b88b6115c0394c158c9e194c53c4c079ede27da48dc64f0a950186030891b1ac1301624e848697fb06c45c44bf997f2280427a89f497f313f427c89e897ef31dc1958c5497cf16642c88e2097cb19941764be1834e154a5ebc5bd1ced2f4e5e389e714162f2627d89f4978f3fbc27f84fd13b12f0628b91be9763194414d85bb1a9e0eac3ed8fa708d2163419d42b98046009415c4ba9915a13e44ed426784ce02242d64b9999ae341415e8c86972b3c8c6cd8b8c91a311ec4684449880e11225c8d08924312e3e0e78dd6971b0a9c19482dc971716d422585fa971311cc1fb83ab1e26213c3f1850d0f461042427c3ab1cb23c4a206c5d5041609fc1b68f6916623d343f8840c8cbb0dbc332829f110e1e0440986b886e7194c14d865c810f17a410d837303c23c4442790df010e09da037c06f1d812e1e0ff820505b92e162da844b23592dd62e18dba96e70294144823a96e30db46de8d631cf12da6109908696c700ac05b870296bf04941eb849f0991121e092848696b702e482f4b59869e3de432082b712952d362778eb683bf11ec6b381df23152d2e36e8e1a969314fc32b86448c373c44330815b13f6186c50b835d1691186e33081490c22186c58a89d09693017c27c8a0496870a9c16c4b41827e418a579c0ad15e60caa216c3e1085a428259ec62306792ce61ae84f29663082c2ea827f22c2436a131c30b04c6369425b4b25a2921c5258ac3f71f8e394a1a9d0ff06a52ba66b6905292a3021404f465f87de11b20efce1d03f2077c1e3867d0bce15844a884b7233a044409c88df148610f21a9c4f909ea28641a98de513e90d4e27b84f913cd059e1a990bf042a0aa432f85cd0386059a564c6a1238d00be326802e9553082c1164aa58cda1a62551d1b10a592a8640c86b0949300ac01883f70b6a3a5c524403786da00dc1164a8b86de376253fc0e521d10b0e3388fb8805f00bc01682c294f7173c3634a678dba1fda528c7d515212926239913a92bb192c239913b0f6a1e843d3c02b006216fc78741f7816e07a43d3895c801b00340fb4a43801a32a2511c00d213125860068df892b3003491947d1801a1f42224c00d08911e26006878892af00346a84951801a3c724a7c00d1f351fae00687ea9297003476f4943801a446a4a0c00d218924f60068ee8926b00348bc4933801a3bba384c00d0e1124c600690c8925f0034893492d801a343a493c00d218d0ab600682ac924b00345e34917801a245a491c00d2135246600690a2921700346d64909801a3e22482c00d1b95240e0068edc91f3003479448ef801a392a110c00d044123b60068e4691d7003471b48e9801a3392473c00d1281238e0068ae891bf00346ef48dd801a371a405c00d101523660068d9291af00346c54027801a009a039c00d00e5234e627822719b523463539162919f132c375852a900314e432882991001232e32791f08c271a8430948c586be238a177c5bb05dd23063269196917b1aac75a42f987de0be245cc5b9243522d6326923a915b1b2446848ab8c9e47ba218c5ef08611ffe2dd87fe915316ec7d245ff823e17fa1a5c3d3069509f6202827c84f7196413d484f86e6213a44fc1e720f10e7e23e839e913b0acc62843278cb20c9a44dc6591d7d226632c8eae912f19647c548958cb23e7a16cc65905b1224e32c8f5e8c5318a4315862d0c4e0b1a162c6a70589069600e81a49123192c76d478d8cc21e32447c59722cd222e2db8faa910f0dbc866408d8b460232442c00d07e2)) (q (ReplayFast.packedGroup 6 0xd9453b8a3f0ade2b841058b290b8644845eb45db8b862ff22afc56706ca15bc2af84f70d462c7c51e8ad7163a176c3f6455f89ee2ae221cc4730872192c77e881910261ecc6aa848f0ade157c1b68dd90ace2b6a2afcec9155910e656f8abd0ace2cac29d85d90cc210e42b78b26887311cc32783ab0b76305c3c7848f06722b243da44318d2225344ac4349865e01ca165c69100260b2c32a834509de1afc2cb8ca8868b004c13042e98aca2852165c26103522874503827789fe278a0fac1f5140d09864fe8a1d09f2281a112c5b912f507d627c89fc83e7170c1fb84730f1906a64338d6a811b02746a486dd1b96254a009c1f3002614fc2a085f1099e37ba009c6910be207cc0fa83650d4a19542678d4906ba098400982cb169617bc2678671018a10d470b808d0872012425483c7078609f42d582251c6a250c03481a904ed0b2e2f881f303ea0d9426786710596352400986a51b12098473182e902e248e464086d313990ba60c484ef101d0b2e6a480cf1b26477211fc5f11ad907d611f834520ba17c4376826103ea05b40b88d6b0bde38743698e2c83eb07d411f834520ba17c437681f319e60984165825b069248e46a28cc719d6328c69b8c9b017a0ba46cb43499cca08fa165c23f1ace07d40f98cf304c212ac25884af0bde10cc2d384f305960d220fac23f068a41742f886ed0836098424b8435095e07d40b6817102d232420fac23f04c210d41e385f1068a417437681f319e617bc21c8cc90b5610c478881f506a10d160f9825f0be2098411f8c990dda19dc35386d10d0e07cc67989231fb610e470b8cf914fe13cc1a2855f031132660f98cf3092e17bc12f8fdb087210d41f984af09e648e463d8c9b198e39644fb8a091e7616d405049238cb21bb436886a712450d266b0910c847f07cc2f88d0f08f608fc34386ed0cee48bc1a484cf09a232a422486cf850e0d9a11fcd0f04c207cc67986cf198611ec26c9173195237ec11f8d391c0e31dc24b81710306328464780791e76036c64c8151095e1cdc69f8c8519b1343e130869109e6381a679c1431c191bce3798e37088a2b3a664c8671ad6386c21a84af2472351472c8a0b141227dc4dd844d198e326c32591431b2e478a654c47b22b9315e2d98dc523c909862f881f307da3dda12ac25504c216b25f7c5b31b864792168c5d50ba628620f9cc5703e618fc2d182d10d76457427942d198ae05c42f88c5703e63f941f8925317c214fc2cd8ed50d2e060c0c28c0117ba2f445d08b7b17de0b420f9cc5702fa07ca379c44b1c6d1af60638cf280ab0f6402a42c98a2206620f9cc5702e219c4348868b03e6315c255869709a217c416484f30d4a0d947c186f31eb61af467980c704d92ce646f902c8d7b33246878ca88593011433886a9224624d48ea41f398ae17c471384631ace13cc1b18365030a315c2f884631ace13cc35e8b3919e6031c02b80690d1619c41f88e21059207cc2a9857904fa0774477919c85931a4470d868b0d2e19c41f885f11bae15e42a982c906260dec1364e2798ae1a440c28183092e39ac3678d6709e60d946878cab1926320c6268e271939343e687827f089625c2735cc551932330c67f8e6b1941219e43384f29cd7037480c872b126e09fc8194e2787961c042258e269cd3037480c4935a2e624d2732cd6709e5156e440855b10d1396e4d084ff1361396691c89cc8623250c18846f39efa1bca407c80f21aa2ea44f3430f8c860c3a196c3d5065924b6276892c990f397c6434e5189f23dba206c5b5081939362d991ae8ba314142e84e4b8cee48d2084c11f02110b0e26582c28fa348bc3e8439f88020e7a723c5bb225538e62da91ea865b02e419649338d5224ca497c659125d24b6354892c9c6f2bec2218ae098af1a5c62b869102ea3e4262bc69118ae05e47c84c578d22315c0b18f9098af062482b8c56924710d470b84390092248a71ac37b04fa1e22716c9cb13ae13e44e64c1f8c56307a165c68b059516762ce85a708790b2e7c082cb14fd343635c864b22ed315e63d8d031a1a315a713ce350afd388633a8393098138761f4907e8c4f189c85a4c9198ae324463d8c9b15d21c022ccc5910b3209c21d4c3a91991385e21a8b7d1ac7168c2cd843898bf1aac7704c4b98be3d5462545a18b42358c9034e09a21e152a6e0cdbf1b8217d22d0cd63049a16842194d3d8b221664137428785120a1c0394a8186da0dbc5404217880a085a63acc751a79381e3678d449bf319543604c85990a48c26fac1bd0aa5377e28b84629b9f1a447314c75884a31d26e5c7f71cfd371e0ff8f629b77051426b4db1815e02d46224dad86361c843a24d9d8caa3c0a6c9c05b0449363606582249b1717b436c4d898caa0d8c53f40138196004c1124d7f8ada01ca164c2c91d41345e1f884d6811b3f6c046843899e70fb42364cd1880613ca040c081013d03565f0826901a9329e1be8ca6822f038408b46cf99a2345c22189dc847f0fa48764231847e08c21a4c3490c82166c27483470db50d2635386450d9e0d2487386da818b080c0624cb799e632da6a8cd51196d07d60fa81a89af7164c2d282509ae7468c57b91a308862b626b8c5971d8d09162c8917e846b08d41224d6d8406435a57fc5d515fd358e2cb914a9aa335446834cd98f160d2a644cd071912) (ReplayFast.packedGroup 6 0x1a4c18a4b9d86aa288c02d805906650d1e319864114460d1c5ef4b7796ee410a5c9c0010132401460d4b6b80022f6c2468b6a9107000401886fd0e8224dc6198b9d11062d3a18ac535030602c213bc04d000215042a18c3b173e2f3c5ff8b9307b607bc18a80dd0e5e09dc7bf849720ca30b2656c529187e1a62098c131025e2eaa092cbb7024a2dfa653c03f007a2e0a5dfc1ed03d22efa64cc05d00ae11b2615c3d307b630aa640c40f07f531fe33884cb1df131d633886551bf2018c34c4c718bc242b43074a839506354247cc4b9009223e262ac4231e592df60008b79091a30ea256c4ad16f92a1e63a841d084631c2541c00306da0dbc5418a86899f1344267807296170dbc3328b0b1f61219e2b58d7e848b027412244498892219a122c2150b9e09146b885ac95e32b542208af095cb11045724c5398aa1aec6294c1f8fea2e1260bc5b11c113056021804901192c560a48b14834f195c0d34b2f854e0b72185d0f3061520260e78f22849318541b68249101236cc5974bfd8bba47825f7c66123c12f5e40d87d50fca19842ab841d23492cf613f8bee965f2cf488c46378c6e1a62596c409080e18e40134b2b9a5e127464a4ac58c9e058246bc64d158915e6928857911ae0fbc21a49238ca6248a593c66b053e2c0a580c5e305164342188c8771a410c36186831095f736c40568c6095bf25bc1b5896c83fb07f40e241a798fe069a302c3e721d9095e044860504ad2b6e0688d86957f19cc3f64abd8ce61a643178312952b1b1c376465f81a6182c32f4a7b996a329c6564a7781b6420c3a242ad855a366251fc49907ae132251bc5cd1be925861f78ff680e30ee41db80711d19255e6a38c9b093e3502379c5ef18611a1634286810c89112637984488fdb19647ce4081819a02020dcc1b905b108962e082248f1b303c60389570f1a1fb453d80331376281c505894d939a10344bc492385363daa487c9b713e2272420689749193494432f48ada44a0a9c1948ef50ce64622453c36d138122462d985d51e8d219e3798b2e8fdb1fb43768d308fdb301c4ab878d13761e343f68a0b1412159c5028979104317642e08f468fdb1e343f68c068c2f1ddc37a86168fdb249c10985a3178e282a19cc33916050d2619883488f1b34b42878cb88d9f1b3c28785111a851b3e662850d19811afe2628e9e8d0f331c2878d468b471aa46f0455f818e46fa213c441084d1126573844116010fee15e8227144107d654a8505153102362f0843c80c719c4031863f245a0fec031808d09de2582046c3fb00c602343488c1e811b0fec03184d1099e05f435d808d05261122046c06307f60d8c00981f500d60234224c6971fd50fee348806307f6310213bc001006201345c9803d04ed0fee03185a3195213ca147c0c51486183a13bc12301ba39b20d4c66506de0a64448406380c609dc0d484d1099e218c149428d8086012421a42778d0e018e13b80630bb609dc0d484d1099e0a3414780730c1621821a2c6dd185109de031827700260cd440a427780c63db41a2406380c64274031827705971b74731427780c606a42688671099e09dc917844884ef0fec031c2cb06ca09dc16584bb09de157c13b82cb06c615bc35f836d09f2272c4fc897700c6263a35fc4f91371157e0d482770596157c2e3827909a2133c146828f00e6229c1058073114e005c00c865506c6232486e890f0eba387a2afc4d1099e211414942cb84ee06a4145867104ee1afc1b386590abe448c14b890d0d9e0b84165918d0cba25b2165c84505951b3e43d82ca8d7f09dc0d484d1099e0a34147904a85270a34147807285230a44149807284ef1afc0098345143a13bc6b582768d7f004c0d48a1b09a2133c130864b0d7e27048a189ad10e6243436746bf80262872224c287059711ec1658366835306a484e84490d0f004c50345db8dc230a2224c449035232a42cf86911bd911260d4909d03520fee00983fa88630de47c343fb93fa13dc4f186911c350b2e2248ca883b3192c8a841a983b20b2c72a83fb03b206a42ed8a090c9610c41b79131134d10c64e685bf08620b2a2edc1a905960fec4dd8a09139a0db432585bf08631abc2b38a0487f7282c0d4c1d903520fec23d82cb0ce2176c44c8431035211ec33884ff214a271c4c586a906b2056c4b9890500522d244ef45db8862192c27f89b5138e0db46f184398ace2782218c4ff13c90fee16581d9143e3bf440d87a113ae0fec0d489e687f747042b78a1283b30fec1ae82cb07f610c421c84d1099e27fc77e88131aaa22b44ed85e10ace27ec6ec836906de269410d8db904de02940ec801088730b2c1fd843109f211cc2618a090c963bf440c89cd0f66123c1d5856f140510c61ae878c87f70fec16584d10872171c2ed868712561afc2188aec8d0f218c282843113b9176e16583fb087213442ed84ff0b8e217c21889da8bb713e41fd44398abe27dc34f84c30871157e27c89ff13723bf42b3836d102620844fd43fb859613443f685c707f6176c2af89490d0d176e49d843115e9157e2e386e723060d942b78c151c5a266c4c185db14250fee2b3855f157e2c5c1fd8b2c8fdb0b2c3c6ca0b1402287c2b786d19426232c4eb46bf86c60d942b786bf06da14145348b0f146e018c56846bf8a0a2aca343c43115f50fee1fd86a306c6))))) (q (q (q (ReplayFast.packedGroup 6 0x145c7328bc08187032c67240998b3614fc2c98541013101ae003869100d5027e3a480c280d731040c1806a80c7132c031406b80d621fc026409d8756283a035c00d000e1a4404e817100d502762cd853f0b261504172809983fe183c91e406b801a001c348804d0a82150c035806323be02060818001177630dc5e88b7b174230040f787a91fe901ae02680070d220fc426a80c5030a01a60008bbb186e2d945a983d9081e3572026c00d000e1a447f5400d8d2e001e0068c0f000e05ac026400d800e05a40264007801a001c034806b202621fc924406b801a01a43208d99201a013431586330d3205bc06b4007801a001c32080691b32403470c899080d3094c026c007001a01342a0853f009d01360268c0f00d20134809800d0262027a034c04d02fe2df2026c00d000e14fc2a0804d009f181c464404d80d201ac006862b0c661a6407d86090fc23fec1f280990102231c081804d000230b40988223013a35ec0d68119176e2ed45d980b9081e40ec1c787130e1a013c3c591cb098a2b9482d41198d2a03f449f88ec82072d8412d8954813303ec006862b0c661a64463800d00d601a407d81810c5618cc34c86091ff61a5407e88ed04b6026449f88828133003431586330d3203ec3f083e50c123fec035806903021a5407e88ed04b625541118c2d0262000404c8bb5167e02e48144099801a18ac319869901f61f841f286091ff601ac03481810d2a03f4476825b12aa000461681310062026483840fb80d200349244081830201ae006862b0c661a64034806b05a6061a035c00d2492003431586330d32231c3158633001a1a6430482790c8236648068e190262001c111809d0102040c61680010062026480f88bb00d6036c07d87230e3e1d3408c81ef148d04660d986fc810314fc2a08a6f14e229cc53a864f11ed01a63158633001a1a6435d80070c7e190427484f2801b01a44af813d001a442419485410a8a3f6408c859b0b4a21fc138400d8d2631044af80690302408c0c1813d07de21fc0068001006230345cb8b3b168e2f145f18bd507b6089c01f81f680d3257c0348169181e257c0b5806992be01a40409013031a0b3c6d78125013f00045dc8c35173e466c5a840818d2601a47ff808112be408c29b40818306257a034c69300d101ae5e68513179501a64af8181188101365258b3e800f1904035806901020be403681ff000e44240b482d8800f020403582f903fe016c43f862b0c661a6428e86e900d216943208593170e288c00381c111e60642003c08100d60be431586330d3214740fc81e50a16013480a8ca7000e027c0ae408180d621fc04080690b4a04642cd85410a8a04f488483291fb209c2040c693010105765bb831481031694035887f0b2602040ae8191196a09341f7853f0a823a1c2308e9500d2166c0b6820506cd05b61a38b9c810301ac1f7853f0a823a1c230887f0b2601a42cd85a5010205b4125900d040b2c341a4415d80d201ac28e81711821030e000853f11f60eac490406980d618cc2a285430c56030c0ae869905f2181c28e83ef00b601a4607817f08ce081407e827d004d081617c81ff04ed0576349806b018604f429f85930a820fbc43f82051d0e3074230892512ca0574196432f859e3cc2196c32501e71c9c42b40c380d618ac31980c30a6a1a62061c06b0b36169429f854101860cc419783ef10fe3a1c586892481872ddc31f800100d6142c01886410a7e164c2a085451fda0cb40c484f10a3a0fbc43f82051d0e307423089652122057421b804d01e61c9c462804301863f6445187411879231642b88ec8a6b14745be432d96fa06144a2409f98560002035c50b0c661904315806b0a6a1a643758fe524a63fec04f8b4f02323f9c88482d9209a0b3600083a1168a302c5a38b5d065a302206bcd7b118e492204fc62b0c6614d434c86eb1ff601ac2d286410a7e164c2a2834f013e0b6490a88c5049e225c46e88ed014e097c92582cd15062eba04fcb4f00d6142c5b68535201a2d3c2d2806b0c8218ac31986990dd6494c7f28131185a142c2c985410a8a06046d78101009a006c06b809f24921f8452d83e512aa0c545ab8b811812066439e872917063dfc0f38bcc969f01ac4a2453592be2d3c0b58534969f1a4c0358b6b12be408c28585378a8215145b683291fb23b4c0928ca7169e01346168001006215042a187030a6e1f0424b906520e22edc5bf8b5f17652db66d7812516d92e0e5ec8f7f17b52e065c081e717052db600083a1175a2d145a38da7172d2dae4af81810a6b1a4c29a4b57974a079c5d34b4f97a2079c5ee4b3b975a04bc606495f8d2602c24a2c001181a12345b748a380022efc5f4848d16d909de6d7827691072e9c0f58baa80d701ac0c1852c8a6f30b40008031110504964af8124862b00040189071177104c60988945176d01ae035825382e22df2035c50b1836040c5ef8cb517260c543758b770dc601ac374818909da094c4518b6b007e2f0c6168001006241c2129cc2d16ee00041d0863f0c8230ec3f0853704020f946bc8223200e174459d848d1866094c5a74b3b96ae01d459d4b61808200ec5b04bc383d6079c5e14c3b8c8232d416e85a50b2630ec4794cb58a7e1514806835f242930ee786818891071d044418bb6985b00041ec83db1865306e0c28b7c97bf) (q (ReplayFast.packedGroup 6 0x206c3f287a10f56204c40c91e302921414281855b091618dc4df89e1081a25f435d871b11de1c4c1e184b68e3744d40d681bd1e262832389c02711f2038444e46bb8136029c10b46378baa1ecc4ae85bf07ee192c239853b0cc2423458191e100f6068c06f814f239a1cdc1d18af9091e124c8e4812b0991122e4db8bef13dd05e62ea837b0c6e05e486982e10d5e26ac7db8ea9152e122a34ac4f10d2a275427884ed058a1a545918a1b0baa140c4f98f0d08e60ae44d78827104a14143b787c713ca43d40a487091332194c78b91f3171e285a34ac2c509da13c459186951e1a1aea34ac50323c6052434a89f10e12265c0d48f0d13591a566ea88131032478c0a485bf07ee192c23986951e1a37544098d5510361eac86989ab0aca353c4d446959aaa14ec3308dd9211a2c0c1b48207227118de86989a28c3f179c7548fb7078e187c245c47f11bd0b16001815d89e20b1434a871313aa142c2398a1b138617542da8503081a27cc24589c306da3bdc4cc8653053618943308a171bca15940ae86368917270c1b6837b057226bc65f8d35183220a44128665053e04bc3d087c721b243d4245901b1e1d1c4e38986450c96140c4e989b3139216cc282836d0d5e271c6f289d08e2716fc38d864b0a0a140c39189c113c627c41b686af0e251c8e6ea881b0a6610fc3ea85bf23491c6e2df8dd5103614cc3ea843f234a26b432e89c08c8b274c54086448e27379450a469589e2287c4eb85bf143a1ae440d87a10faa14cc21f909f0756284c2b282d10be50b16786869509e20b144ea86bb93a6267c1b78644858b1a5427883f70a6610fc35d82c5143620a42ea85b50f421f542fb8411082a2dd413c83ab0122260410d8fb514211aee29985bf087e478c6ea814910363b943ea91a5135a06a44cb46959e1a275c2788a1f09da13c45918685143a16fc3258533087e0fdc23989b113363dc414c881b10323b3c3d08a1908220eac52f4685a3ce3b92322c64b208a267a320c36d06e50f2e1e58c4c800f06c400341a78d4a172c0d3463f8ff6105231bc9c313aa26645d88a108ba317444ed423b907608ea0a3c313028e2f82319c0c71ccd10ee28289e48003000421d44ad800212b2184c0010611095e00082568c57000455f460f80021a122d1c0010b45181e00087ec84ab000412a45ad8002317a2d2c00120a108c60008230846b000411a459b8002335a133c00104cd164e00088d0845f00041174545800225422a1c00114fd020e00080828a83000445e453f80023d7229bc001121914d6000878889d3000489144d18002475221bc0011b3d109e000894a87f700046f4408b8002022a1f7c001222d0e3e00090b6868f000444c408580020212196c00120790bd600082f4858f0004163432580023f8218ac0011ef90c3e000889485f300047c140e580020392172c0010b590b4e0008644859f16cc8d242cd9386289450b42c59436175415ccfb1135d0a3e4ed8bfd137109de08888f884a7204c6aa881b0fca376421483691011089e2ea8c56840b007c01284071015080e0d68daa83ff100c81641f78cba47d2027c5c9042a013a0e5c9f30a0627fa0e3c2a7062507064fd8087134906ce3fb8a9283230db44dc4179a1a626820b6c64b21e105764f2844313a9050e3178636823304644eb413d8c9643c451881318cc627ba092c64b0b7e4804751866313d904665099201143d040e1fa842681f7190c49a40f3851a2ce206bc09518e903560488afa816318d418740958dd231fa01dc03b0129027e3278e46813318bc15c408180c60b12035c25901a900e6097803880d300b438d404f8d562d62026c64f171100362e08774800f193c42740018002013c006805d000e18cc31f922d18490006000800d009e012402284cb013d0006006859b0b4a000443f8b0c800301340278641000e01ac006817b02ee00041d080691b320b9470c8b45115d01a634b804f801a0c94024804501e50036027800724b60032027c00d0a7e1504034804f00d2001c56d800c80d301a400680070c6618ac6564069800e003428f8f8f00d2001c006851f05f201b47c64069800e003428f8ada801b01a40068c0e80d3003400380690286146c706806b800e05dc0bd86970a8a16942c9824f0a7e19046cc81cb00d501a60068c0f00d218ac3198699001a001c320817702f6366434a88c7001a1904034800702ee36640bd900d00d719046cc869500020e845f18b6f178a2d1c5a283fb17e901a63498c410d26001c0bb80b0801b001c034814300c6003429281c6801b01a400386410d2e1a444428099009a05d40bc82dd001901a6003817516fa01360be8006801b16942c9824d00022fac5ff8bcf186a2d446408b78800f001c348806b009a14fc2a2800d0c82035c16c8a2f10fe0204021806881af0204003801521d201347a2800d10fe02040218d6300d6386445880d7116e22bc026887f088230da06bc081009a21fc00380431ac622c42a088bf0092132c61788b281030134006800707e2254c03580d70102310206bc6411b320b6409f8e24810301347a280d70c56003443f806b0b261b0400385410a8a150c07d84d1027e13cc8ef890b010103ee026800d000e0fc4149895281af0134006820310fe001c1f8895300d6164c2cd85410a86142c26584d523be0a3c6c682cc8197) (ReplayFast.packedGroup 6 0x2fc45f68c8301b20f8c62681990e7a1cfc3a18a890e5224dc38f8797203240e42ff847105c619ac14c91d70ca61c1c3f987b10656319c02183990986123c1ec840f207618c422a85b7226d0f8e6418741195602f42858bf117da1d3468087491f523f7439e8a350fbe365c54484a1094a33f414c865307c61c1c3d8848f1a2a079418e8cef028a333431447498e92340a3a6c741087e130c299474982de32723a0cd030e4f05f467a462998aa319a2a2caf318cd0bde5f9812f025a04840938d0119de324c6418ed301c23ecc18082f70c5212ac16943ad87ce43b45f980cd07ce0e3c2a285c507591c8e044838f1e6d1c6e1208f7911be37fa360c5110a1e34420a1c2b702a63a12092c5770d8215d42fd91ab09961bac38d853308c2132c2fd812500e623a40878143223e2af47e6818304b2391238dc6eb09961c6c2ba85770ace233c29789171c751c6e22c852a8d83132c2e844a9895211ec03184cb0866165c36084f300c634c2389c05103311c2e3fa879112351ac663282e718b51a562f586211ad119d618a8e228c8b0e6429746379c621692305c5c11ce642cc11445d1808a38f22b9d129103510f62df864b0536184c55043f387420e4c20883f3087a208c2194081868a1b7433689bb0ae60d8c1b2899112f2162c0858a030b963a4404091d909de27ac4ee850113ed162e1b486d68ae71b746fc855b8b22398224aca95215d12467838ef70aea3e12245c36500650ea633884e886c316d4888431184fe25c2147c28f06ba017c4e684fd13910a3e4d98311051e0d842778f670b8e274a1b0c31106c600cc4e4850315a90d0e37491b8851f2724331828f1b7e20a43ea89b306220d8c548834300be13f4516434386c2459427884fd0a062b42188c28f1392198c188834314ae36fc41487d50caa2a445108365169a017c52984f514a90d0e18884bb09e213bc52a84f914a50c46147837313910a3e1b7836d13663a0c4cf411b86ba017a075c11b01d60a3a113c36d15ad06d6578844b088a2b2a0bcc2ab068504f61b7896c814b413c693406b82f23c3428580a5013e146428b84cb09a613540bc84ed0fee130c035848b027a1a5c2d9864b0d622c2426188190f6612442478495036a34246958cbb1c8a0c4409483d9017a096412f8ce9060a07ac83841b589861ab41b38185050e275c4fa81371d3e32cc509857300e504f63fb84c300d61a5c09e8efd102621dc7228d551b7e0a1c331890e827b1ab41b38185050e04dc65983a900e60da42b6813c80d70ca43fb806b171a3c1c2ad8f3902e206142d981b5044e192c58486b110321ecc2488c0317462ef45aa870b0252369a113cb07044d01ae19482a70ce606047d9806b1f0d156e3fb848a836b0ca415386590ce60f842d2806a82f313b4052809f099605e46e7855b09861a742c582cd1402275c4fa91e31d3e3754239864b0292284c40c8ee513363c5c0da458b828e26c20bcc0a5013e13b4265848b00ca05e22adc0a5013e373c2ad417982f227f22adc0a5013e132c276848b0ab6192c58489b1138a1f4c4fa455b8c96051c1709044891728744fe850313e1051e4d28503134502960a384d509a6132c28b86eb09da0a4c05243e18ce619642d28f86814b256484e80a5026d01ae0358312877b19d45a440a5814a31c209bd069026e17420a3c6eb07321fdc37583990a66118422f88e912b21bac299860b0286117c23084590ce613b41de8e450306051c0879068877b1bac299860b0286117c23084590ce613b41de8e450306051c08785d0877b140c2828e450306051c08789d88733027c84e8124851f3b4c7df8d98824b13c40928a1f09e2049404f86eb051e10ec22c8532851f049427684f113fd08ee46f91f7004d03ce23f81dd01e5078e01281e2824b027c37584ed024a08ec147420384062c02147ca01073214cc22c828e873319944d2423b824a027c37584f10a66116411d856f0a0a277c4d088b9136908ee2b7811884070e3c0448e14824b027c37584ed0a66116422f83990bc604942e4835921620a2c85d8f51047504962b7821b0ace080c09285d08733027c375853308be116427685670436049409bd0690a0a140c4ec4125877a19c48538125026e424c1cc8000875f0dbc4d2420395ae28f458e80291baa29b440d8ee506aa1eac0b582031e250d0e0dd82d8859b192c52742b984fe17e204fc09f0dc60ae2162c35511350ae6731809e82f3278c28089f082bb19b461491bc824b357c1f0908f1bb6429a04fc4f109da027c4ff809f09da27f4092809f09da16cc0ae864b139626e41b686af13f6159490089f882bb175427689cb1baa204c6aa8fb11e1a2692092c09f09da280204fc4ed09e2057428e82c50d2a04944ea847307ee286c4e185d50b6a140c4f9867106da10344c0843b013e187c50b82cd0cc2356c41287c7124643d44cc858b054e0ca41af864f1cea284204fc36d0a0627cc23982b9135e20a441388250cca0a7c3d087b30f8e1ddc4918343133205241af809f075e2842092c503024a19144e989b31392175428289c70c3e2fbc4e841258a06192c591850b0b7e141409289c113c627c432e836d135a1abc30f8a14824b37544098d5510361f543d585050b7e140c32581790ce6122c092861f0aca353c4ef41258baa140c4db836d0aca0492245c5d51baa))) (q (q (ReplayFast.packedGroup 6 0x20a441287d5152225e41b28b4d1e0627dc4e684731ca244a44918a03132219c4074c59507d61a4466a40d581aa282c3308a050ace281c02789bb129a003406a8a0b0cc2281433289a70cc627ac32a8b4d1bca435206ac081001b2824325804f13760354006897922a243fc4d3400d8446035402789bb001a264414d8a090c9643fc4d3836b063646cc3b687851aea0e1405d8123140a14ec33488ff1e12074409081990e861d8c14285b31d3a235c2388a3481ab013c4dd800d13220a6c504864b14163d2c7a48661140a1594084400d809e26ec504864b01d2282c7a5800d12f20354082400d8b82003435785d5140a159c50340e99412192c02789bb01d21fdc4d381a122a225e20d0c6a70bda08441ca810481d303a450281238aca04165018105141103a650486e1140e174c07481099406041690089cc81d328243708a0723ca206c3ea85ed0d4e440c6e4897881ab282432585651f2628145188a06809f013c1a28109020a176c503404f9416013c50380e9139a048c06a87cd1056434c74189a68247218c505804f140e03a43f589f706ba195428189eb0ce23de4384890313220adc15789a7217a25e486a85cf11be1502027c0351412042432581a1139a37544098d5510321d9c8428a0b10c6269c7728fb10246177402789dc83431ab4084815b13ee05240198a0923c62732084ca090c960d541ac89790212282c0748a070d6a206440987670f8a048c06a89cc824725e44c8856f140606c47a08f11134d0426336835912f20d544c88a090c961a7435a88190212269c14c831b1182280c2b286570ade2814503853b0cd23c5c3b982f10c2611bc4f5836913ee16b4910410994120d644bc86b510261f1433683751e2205240ad89f7220a40bc4ee410581d2379c50540e98d9203a44d382af0baa2824325810506d23c147e28978820b1b2407489a71412192c5188087140903a650582cd141103560a4815b21ea27da064c0e91d79020e19284be802f005c635817d18f5005e63580d518d22d9c6308083002e0cbc62c408380b636c405d8ccb007208f40414017808a316c06c802d024203241718eb1020a0aec00b872e81930354634804918e6011462d805900b60ccc15d82f71e31005e06a8c69008e319400b80c90d2e079c63c8c63091a0eca064c04918e6011462d811f01aa31a4182870307ae032206ac047008a316c35881b70212035418f8c5881ab0714622802b036e01246398019046e035409183d318de1d3c1db8c630a8e0682091c1b7008e01146328c5b0246078c06e8c5d02d231aa11bc17718f507160bf8c6a8213005c02d82bb057a318c0e28109048631aa084c05b0576005c15e8c63038a06dc02380450d6231940f58c5b024601246398305188a0e6462c81090e5e31ac11b803916c60f4c1d9cfd718dd0e6615d8f30857b0af462c8c6b030631ea0dbc04918e601142518c5a8343011c63281a1008a316c358839918b23cc415d81b70e8e1d441d94399857a0c7e78d810885ef127c06441e383d60b9c43240c98d2e31e201ccd0300720e62028c0c91cf500e601c8d0303263914028817119390146028803980721a5c680405180a2340c0c28e4280a300e4680805103c604fc1f484a109ad078e0f18c4d029200e468082f71906036c2078c9307b20f8c1e883ed19fe33dc839870d0e5a0c7c08243e38072340402884a11b750f666778c8301b6313403b82f707c600ac2078c9303c633ec1ec905f074e129439b81510756052467b8cff07d200e468080510942135c037856f140613d44f644a5807a036c390872d0c7a1d1418e810487b31c342f0872d07b1103e0a480391a02064c0288139081e0fa601c83f11a01078e6268149007234040c9805117e60fa40f18c9302721274207c4d700c6061a0f1c0dd007234041f483a107c60bdc02884a11eea36ec5a08cef19060dfc2528545020a103c1718ce71b4a0ec42b281e28bc336b4386454581ba01dc39587290e6a1cf40a884f50331129606e8077020e3d5c78c872b08e6194c49b8735091e40cc0a791550f61128601c8d0100c633d21f1c0391a0201445f980bd016a02bc67f8c4d18ce0fb41f1449d827e3ecc76980e11b5e368c255860687c71c8c7fb431f863e1a5c67743ad81c2420201cc039092e126467e849d19263ecc26184a08073143c17b83e319fa0f5c01c84c9017a02d405787bb19fe31346338793075a3d4467d841b06950f8e68184c307c612861c991d088ab1cc439487c30e7a1c4c264440f85ce0f660908f2e8083010401883d320e10eb60288bfb1ffa17841d643cb8ce21a646ac909280a3340c02883998e4e32aa028c50b05ee0f2c64e816f189a15141e58c9d032613b40288c9323b60e647868dd28733011409c8f0d07310f2e17b850b0796406c1ec43cb8796320c1f1c18319e90f2e11183e305ee13c428583cb1fb90f8e05a80af189a3cdc63343cb87960f66626818519e90f2e0cc873d0e66036c15d80f5044605240c9809100ee061c0a7833506cd01463a08d0307b233fc28b8d01093a32ac090850b0796320c06c8c270e521cf40cc8051090d0f2e0b58181079632721ecc3d91a06060462683d90e8232ac05e81211a06142c0cc873f126e103c8308cfb072633f43ef83e2881f340c03b83e382d632721ecc741195602f468181210a16) (ReplayFast.packedGroup 6 0x9e4779450986ca367437482f489cb175490c8c49105112de1b2805f096d096612c824a896f12dc00644e3980e19fc47c4301854e19647d985a50602366226fc181216113463608cb10a1a32ba25bc48b096d133e33f8606899b0eac3d587a11e2635bc209449586ca173c24a44b7896e27f425fc655169912de1b284b109f22872258c6dd1b3912a609a8f8c85571f4423d83a9086e0aac1e181dc894b0de434d43158baa0c52250c5ed06f21b62121c3c7019a090c25c40cd878e0332242c1ad111511ae860904109061b0a233c51d0a4214640e24237853e0cea008c011046d06e600881b8838b00440e2445b80221c6a228c0110c8908ee008823a813f004404f406b802201aa102c01104090ab600882ac886b004461c44278022219a207c011099d0fae008878c85270044149429180220a42143c011050d03ee00880fa87d300446c643e3802217ea1ecc011187d0f4e0088968876f004444243b580221df21d9c01110050e660088958872b004429a43778022253a1a4c011084d0cce0088942865f004444743258022250217dc01112790bde008893285e3004438442d9802224c2166c011125d0a56008892c851b00444934221802224920eec0111215075600881d48203004448440d78022241203ec011120501ce00888ee80bb0044110405b802223aa02cc01111d1015e00888e68093004447140478022237a022c0111015009e0088026803300440394017802e47644d740178b6617ac3538065001a19b436d8e6106d2005c35c881f0df2010c4d1801909ea44044d2896d08061bcc4cf86bf1351010e0088dd7078e09a40ee8691096e11fc669401980ca00342d985eb0db60ddc4ce86b9102611a440c87b310361e841b484f50a1e14444d2864b1e42006419f86b714ee01dc03e8415133d0066103820b07de25b42e6920b1351005e032800d1356267c8f2881b0faa2e1200ac5b12359004600c885700860a3400a8047002e006428580110092011425c85250a2e328c6638ccf1935011e29185d080330064283804708a20062023c015002213b48998850802b0034008804700b20a347c68019002a13e442f401580b20054277805b020221bc0c5404790f6011c00c80570c9a20f41b7904510e6159c4358c471099015e06b8838808f011c0088f111089011e146804701ae006441c864d053621ac3309192808f015c024804700ba0ed42b385e708d5035e06b82950bc60a3402b805d0bde11aa14ac2cd052a0064364804700862352166c211052a006416688f1114223848c785d906650b3614a8019059a0b6446688891042236a16cc207052a00640fb88250eee0b646da888c85b31bd435a429580223b9202dc28d0c323d9c3018c98802300643648057008e010c02d801106d20dbc1b68325107a211413690f90529004600c86c900b2015c02d805d05b2217c0ad82f105ee00441bd42f1851a015c02e84ed09be0bc423242f78092010c0228c971a6631b4251842510ae35ac42842d980320b6417ac4f900190b66024804505b242ac42b42d98a06006600c82d885cf46043f9401980321b8c37082f68033006416c828d213a015c02e806508cd079e67482e71a11071e27681e681af19cc0e34019851a015c02e82d908ca0bec02c8049002a00640218e1b10220bdc2799229090a171c8c186a70caa035c34d82f51fd10bee14682fb10ae015c02e8e1b0cee37cc23542fb892e48a4024804512ad0bde64c828c85e3015c02e8c1508d90a36146832f10c10a36426828d05f60bc4197887305ee160c42842f785ee01240218435190a247217bc4ed05ee217a199c2cd12b50cbe17d8e62864b016402b805b00ba412c31c8be707f60db442241c7808e01140e342f185f601240218435190a427448e8325122a13e427e82f0864b427448e81250e490c7e3f891a6862b3da43f88a9085f70bec3718043009210d442882fb062a003442f922f09f6215a18ac4f700190bee17d886085ef141417b42fb85f60bdc0248045062a42ac2828928862b0bec281800285f70bdc17d831509fe24ea18ad0a509fe13ec49442fb85ee0bec4a4892b214a141c48f42fb85ee217c024804309da2a1a17bc043009210d442842f19222429448942d980b2015c02d805d20950b3633785e8838f0ca40e3410985f63efc744810906f50af620184e102ca1b0a15bca0109de287a131c5bf236a1ae2127c5d7235107e66e780d78cda1b7477c40d388f61aa43388b48819b098c2f38dd703f203348ce81391bca1a2c0698a430b3a0412069c4330b4e1342066c3f11bae07e433d85e70ac2077c15e80730d22159434b80630956190c31d862d0836125c15b80d31486033482a90a9049e035c6cd84f305b2150c64842bd895635f215bc62d0951098e1f88dd703f219ec2f38561099a116c8ff80728487375c0fc85d1021e116c30f423d86d60f3a11bc65912320b4a0dcc01d12320d240dc41f38ca614220f3c4e509c6167c31041e386ba1b120e8c2631a45071604f852c810b021413e41b786d627020d0c269011d048e36e8e5c821319dc18a41058cea12c476140d58bda013e1bb86da801b013c4dd800d01aa281c01984bb0ace0d8c1b284ef140a26444bc8081139a27dc14d8653041607cc50540d5801a03540408a0a81ab03540068655009e26ec1b685d51b7a)) (q (ReplayFast.packedGroup 6 0x16ec3ff8d4f0ee205843ed87e307ba14343e287b721ea22ac0fa807701ee012c4a3800b0f821ce4264849b21de053a025c99b1a9e1f8c3db88ab01ee1ffc3ed87c521ea01dc1d584730ca207d43c888190ee20fdc0b0850d087e0f7426180b9005616ec29c86a1009606bc6b281cd12ce002c2d48739012507360018e92835f353c3f187b70ffe1f6c3e290f508e619440fa877107ee05841ee80b9005640c4386863d12c62294245920112cd012e4cd8d4f0fc61edc45580f70ffe1f6c3e290f500ee0eac239877107ee19440b0850d07ba02e401585bb0a721a84025800b0e7206bc818870d0e221ebc2298421083a053c3f38705041a1bc20d7c3ab1336353c0d781e50f2220642a382231aca07347d08cdf09e22cdc3758ce081271f1487a83f70d420802005c0b900561e5c38784530126108420e87e70e0a082400542018842053c10587e683eb11cc1d588ab0256123a030c20b05360eac42d875d00c21f6c1be9154839344d40ed8df704e1060673186dd138604044dd8e630dc2060473185ed0cda1b6c0e489b71382010c22589bf0ba608040fa89b90cda112c32588cb204226f4074896e840326fc4db82010cb243fc15542018ba607d66ab8986839316fc4e089b51baa206c3ea91ae837711ec8b980108303043427d810d09ea375473186e11382206c3ea810d0bda1a9c4dc89b5098a3a7c20189bd186225bc13f8b8a821b0034080c6e31cc503f66f28c0680bf17bc5b940478b9e0d9402f8f6722ca13c408681bb030203f40e4821302022b5c0238ae109ee2b3a080c1f500be1a942e78f6709e20434315832904260d9415381bb030207240b59165051e01cc0808201042e203a109c1f500be04341b28245047206ec07a86a50426284a122c1c31de908e602f82390b9e0d947b381bb0302072407e84f122ca011c1228b0f0a0a2bda122c4f909fe2bba11cc1f500be06ec07a83650d4a084e1d5864f1dea18ac0d6846f1cad07d62e7836500be3d9c0dd8181039203f407f810d09e2459425b8211008e3bcc1288279051206b40e182130b6a08e412285d51e2607d43c88cdc848b06b410880f50be2112478984cd0fc61ed43d188ab05de2bd211cc36500be45942e78f6709e204340dd80fd03020724023821104a2070c11c8b29163a13dc57e423980be173c7b381bb03020d941088251038603f40e48047096e13c46b99165021a03fc7798289035a084c2da82790baa17dc3f88d551f6208e454f421384262b4c56684f715b1084e13c864f03ea109c57f8c1683eb16c42f884490e1617d20e4c21321f506ee02f836503920b5c0dd81c3035a225c25b85f10b9e3d9c278810d03ea0914571864f008e2b3c22485d7182d091602f81f506ca07246cc829705ae070c25b85cf1ece13c478391650baa273c29c864f048a2a3c5688665225e3ec2122c05f03ea45941b284b71e0e072416282d70386273c0d6899f0b6213e4555921910521eac48d423989f22a6a0fac05f22ca173c7b384f106ca072416b81c3048a07d400684f913f107d625b824500be0d940e482d70376070c0d682c5112e173c7b384f11e0e459412a82391e261f6c6aa9219008e07d212ac44b0baa3c4c1d587e30f221e8c3fa851d0825091625b85cf06ca017c8b28f6709e204340e482d7035a070c00681bb112e091458e8f130fc61e8c8e0804715e909162da844c8203007c00d809b020108e62ea8abb150a44a44148fb08393173c02f86932305017e02f810d86ca12c2037c06f0d9d017e1b2805f021a050c1b281c91ef208e4023c0471c0908e608690f7101d072608683650d4a12dc87b81c91d0617c424a816f048a09e42ea800d09f2272c0f1c9a514b2469a0e4c4b70be204340f184950472085487b83650b9e1a941438da9056e0d6c1a7815702de09140fd825f04aa0724012840b180e17c46eb8fe30af10ade11c8dc7050f12dc2f881e3021a125410a90f706ca173c85d825102de050c22d880e83c704342e7800303c508e6143823913ad0a1e79584f1001908e64cd810d096e112c79584f121ee203c79584f1021a08540a18e0509ca011c0de84be821b0d942588395021a13c400190ae821b04341ca84b70be21ab415b8494821b04341b285cf09620e5414389d70472284a143c365072a367437484b1021a00344eb8279042212dc1b285cf0b6a0a1c0488251089b06b40268a12850f16d4226423984223bcc1258091035a22a2086c3651b3a1ba4006836509620e544eb836509620e5408684f713cd04361b284b1072a266c1b28d9d0dd2381427284b7089608442e786c70be212fc0de8047021a08e40bd8693196d04361b28d9d0dd2173c2588ef309b215c43488681050e043460344e5896e17c41b285cf0cbe258477944bf86ca173c3638d9d04a21a4c0c08c88889b0fdc225863f171510163ea87a10b6a105428c85f6872b148c25f850913960d946ce86e9096e0e5420288290faa3e62202d2190d920db46ec8ba9134a301c6f289fa872b0d946ce86e90caa12dc2ea86c914d20db41b98b05072a101454c844d105237645888de5101d113662484b6880b139425b439586da0dcc582829b0ca612dc2ea86a5089a110c5768e05080a10041ca8a990636221c5c88b0b0f0644721cacde5072a2c4423786610c49148e25f8509137114768d385198122) (ReplayFast.packedGroup 6 0x34bc1f6816b027e135c64f84971e7631ac06386bd0066032a01dc40f0ce2189c260854308fa06e4039402b997600c40028c950076365c015403b8076014c24b8005192a128c693806985c6001464a86971b1e079a029c005192a32ec0188a35005500ee0028b2b1a5e32ec0028c9502421154734802b993e05ac6984009806232ea002c02b000a32ec00485110a1e34ac6988d2f0272084a004c02b001234bc09c8d17001234bc0028cbb006204e426986971a1204b41c1819919ea1cf406283e9151201a46274009800a32ec09784c30056002401d90cb0a7a349c1eb8499147e1eec3c983bf071a419a01dc1171dee36ba015cc13005600ec69384b50966014c8658daf01c21964163869880d300241144053814a00ee24b8009005634bc1eb8005197604bc28784c90f761e4c1df838d0696419c6924031816a02f4627402b982612ac0028cbb0056144469580311a1204e40028cbb03aa0912018c68f0a7e0412015c00d003f001465d802b1916049c00f8533095e349c69584970012001465d82090e7a1e4c83d803b20b500ae00f8005022a14ca00fc50b000a32ec01580411a5e1144297809f025e19fc087845f08b2088466a81e51a4a00c41ed90cb003e0c1483840418a2e34c2004c071000a01a4004805300821144297809f0cfe117c66a90ca80e3002403480530082106c25785171a4e10946358f510c66063a034c053008200146958533083a12bc69340538082106c00280692182014c0118d2b209e1074693406988a214bc04f84ed026e19e437240538012001402090410a2e062a020c0410012106c0028cbb001a14442878d2b1a5e0fb47f99041030d01060028cbb008234bc287800c8083106c2578d27083a1094695855f18d500ae05a80af189e01fc6354009800a32ec60980090a1e1274697400998263ecc20d80091a56007c63584251a4e12cc119401f8266001465d80c71ea218cc0548c4f031a007c05a8b9b001a349428b809f1a5e08842b4812f03ca423c0208d2680133ecc002843f083a349c25785330019001611c802b0012001410b8d2f191604ac24b8d2b07ba143426487bd0e3e24dc89e8d31057605ec8658c4f079619c405c80cf2062234c66a857100e100260fd84a8800b04a40fd8129005634bc7d98c8b025600b478f82e31f9203b438e8c9f182634ac29583dd000a0c1463580790166108c05187170c7a05ec0718c4f0a7e0bfc1238ce8800b001469081291e3e42143fb802b0a5634ac6098135060213c40bd8c4f001220dc440885510860c5c43c4009817204a478f871d1f92006c8b7841b005634bc1ee850b1f66322c095802d193e002401c837d012634242d482ff03d233a2004cfc91e3e3ecc6458c1305c603b438e8c9f005634bc12d8ce90012038c346853e80130f7409580690bfa06bc692879300120e4c0298d2681270a0413f8092800b1c747e48129003645bc20d8f1f005634bc69583dd0a56142c7d98c8b025600b464f87ef060e097c0718ce9007200fc05f817b0b521bf4627827f000904a60158d2f095234ac286800c811b432c30283e718a211941c9808c814b0e4c693402b8056014628d8d30807734941c6906c805700ac7118c1305f100ae02881eb0276327c6278077014a12bc6938497083a00ac692834b0f324182015c0a5095612bc6938c4f0276327c08a8c8b001a0f5403b8c1300561a3c29f402b8056342411781290076415c63541eba4b634aa08acc130939029609a81150e3a327c09a8c13003603b40708c8b00a23b0c18080a522de321c15e8c06814b313c0118c6b03d6414c20d8425014907ae6278c6b015a0c1401087170e2a07ac49b8d0920623cf411181fd11a507ae01683190252038c31e83d109ad038e68481eb03e207bc1178ce919ea336c0718d2484a30e4c86542339f6608cc76942478cb201d419582230e2e1d4c44f8cdb0a9e3f3a122c383007108be68481ef045e336a120c16f1a6108ce2678dae823b0344236842f182610d46848257023a34843008266823b0df401c40c1813e14ba03fcf37048216442e68f510616349403f8cbb02f634c203fc2411ea208cc01c807f048e336c0f68f370b92030416d8d2700720e0c684811d001a1af42878d2e823b00e405d850b08ae010408e8121024e236464a8c8b075a34f2120cf370422304c19642339e6e304c11940bd982602f405d80af1a5633d46358f37046708cc120832c845f342460981eb03e233a41178cf4819f050406783d3076e3494697848d191608e60bb8d308453414c6354217993e04ee0b28d3081c70e841db90cb076e34bc067813b01c2038c82681d5192a327c6938d2b04b6127c20f8c6a83f7147c698404983f60122109c3ed1ec100967eb80250e9d082605e82c8833f1b740cf8dcf246d06561918195070d080626581c481bb037460241f58906009a0e9c99b0362260a050cf11029202820e6c37d045105861b5831b15d5024e00286fc8017275c005899b0ca214e435083f708e629241d587ff1a9e05843b887db0fc6112c3e287b721ea22ac03b80f72402024c24c849b0e0a1c1c14d829d239a251c4b3811b11e9024e4cd8093001506be0e987550dfd024e23987710ca20fdc0b0844b07ba353c3f187b703ea110c26487cf0f75012e0668fb68017275c239899b0ca214e435083f70756)))) (q (q (q (ReplayFast.packedGroup 6 0x25400685c7008e260c27e890e827f03fc09f804712d503fe0a084bb1ad604fc04a815701fe266c424816b001a1a8c4d88a1313ea275c23884c5053e19ac3c741579ad6055a0b5c04706c622b20abc095014504fe04a813f09de35ac25d8141014504fe2778141080613bc6b5813f0bde055c14d86a309de011c4c189f504fe082c09489b102d63e5c1a083690292139c17b80b10b96078450990e5143105ae4c1877b0ef21d7c0f98e410505055e02380ff06da0dcc4ba41418dba1a5209fc13f21ee011c0a082cb1451050687b85f1023e271209fc4ef1ad6025400690f7027713f44db40d7a2d6056c06b413584fe04ce332836f1b81043e41a810e8243192c7e2410f94221b24023835d12f604bc4de40798236088c04a81210d46082c0998e911b0605c40c28183026a16dc13f80390aca38046b6810f13ae112c63b8ca118a6323c195807901b61c5439a815107ee286409cc5d3211a0c7a087c27f0caa1034087828f0632006209aca1d06da3a94705882d1bb20ba2099ca0f0242046c097c9cf081a284a094c31b0479048608d8223024209fc0028039137a02547008e9102e206140c18d6d0252112c4d9412998a6323c6508bf700ee036c5924121958e2b0474884ef09f22ada08fc6dd04460aec08f411b8cda1b7c36e82230576046c08fc27f00721fdc08ecd491cfe07e208dc11b023a13dc4f18b4b09ea27c208ec4ef13f9046e36e84bb1d22283c25d86dd044602540cf827f1c0200e208bc53b0bb22b2208acd4f0f5a0052087c36d079d025663e809482130e6c4d9409589e21ba48e985cf097602541a18109237600ac08d8503121d025637484cb012a13c41ec4109808e04248dd86e92372046c4c789771372272c03089f8821304243748c2102c62012084c1090dd23082084c6e909d614bc26a86e909d614c4297828d008e18648dd810f0c66042410c8e290c863e8c0d5410f8dd213ac14690f72376011c08a837b021d045610c8619226a076c0e48df70b32167c8c8410f89d61ba42988a4d03aa1572084c1d71485041e6ec8994820b37ac1ff87f281bb039c07080dc81ff103414740fd86da1dfa041c2a70cfa35340f08083016103be33981090c6e1fe418440ed93fe10ec50f40eb86be0012072c5370191038e1cf802681c3190c15880ef06490326344812509da35ac07380c91b022a8c6e940dd8cfe13a206cc67721860142068ca7b1a0a0e0467640cf8be20712065c5ed05c1029602689fa811314dc180407d836200c202ec409004d00f62f7803c807702241fd4001800200ce19880ff113500062bb82a90cb21aac019867100ba01f41d482d308fa1aac0ab8001073211742054033a13a0884019803b05523e340528eac80770aa401d86971b3100ee34183ed0552196435582d301ca1274707821b191a24e40ab80cb095a049401d845d101d032e8708000818f14ec2ec86610672163a05fc28d003a08648b881db0b3e354c058915c817b0f7406e40b9856245ea05acdfd06f502ce1de83b8815f1a5c02c409784da025c13740ad8a3601aa055c4670dd9029605283ea8153137427940a582b613ca051d2271439027e0e58a1e811b002c571405980b20504045c19d07310166375853308c2117c02c8450810b134c14940218036008433f827680ff0c04075407186ce0012034c0130d0d014e3518b2680a31aa40dd404d81fa203a024c371172101060928200807b022c04240318b760132016c5dd17ad00ae0058a12804b13e490140198ce2018c34c40098c1a3802002c005001200140558025005634c4865817b189e02e40568d2b18d6147c1f38052800b00946978005192a00ac64580d900620064635802d1a56392469884c502ca05ec64f8c4f05be1cac39789370e322d6c2209052805b0064018850b004a34bc015850f197603440464019804a34bc018850d1a56031c2878cbb000a2cac64a802b1916036408f802d007a0b7c39780410e06432c1f38018808300942638d2e803307941178141003100c60128d2f0082349c1eb802b191600c40028c9501b2121a020c02500560942018c0251a5e001464a849f1a4e125c015853d219500960028c950056322c08f80250a16014465d80310082066439e873f0e521c7c81c85ff063a0122020c02500a232ec018850b000a32540158c8b023e00b401e907100d201046954069804a014465d80310a16001464a802b1916047c1ea8d2703321cf439487012072125c034405180a20092024c6971a1100961f880711a56001464a802b1916036408f807f184a125c083872f0d2e3c6415d8005192a00ac645811f007a34247198049007202fc0f89077004a349203fccbb00e234ac288800c80e3001464a802b1916047c1f68071193e027c0c981871fe6106c03f8c6b015e3cb446182750e2e125c3908745063636ec684409fa4b632ea038c071092e001464a802b1916036408f81070e5e1e5438c809f07da10fc60980a30482313c1958c6b085a157c7538d27083610ac1a58d311a4a1fa42798e210b8a056c33f82e10b363482051c3ed1fee118c35e8c4f083608a204fc071092e001464a802b1916036408f908b006605bc6ef86bd189e106c6358ae9020d01c6698816519760fb46dd8d090706197c01c4053823a1192015c2391976001464a802b0a1614442878d2b1a62) (ReplayFast.packedGroup 6 0xac47f84081800e286a039c6770dc646f2038c6e31cbd01860258dd7078e03ca023c00700e100d600389ff140226e432e89a480630c1c089402588b21b8c580401d943e001e165800680170c8c8834007800e011c00e89770016025417a400b800e011c4c140078016007404a8031000e171c37391830ade00945688ab314d2018458740258dce00742e391830ade3e842b3898f004a0e6c00e811b163a03f458c4025808e00745558ab5075606c47d18ce0800f002c0b8800b006200744dc800b0062001c0128035003a020436e8b4b023e00141b18a60806b00744e48aab16960c5456b4025801600c401a801d00e6009447e890115562b2c09f8109044d01ce00e85d713b5009600e81b5004a2abc206913f15ea1fcc36e91c50365009600e80730102009455c4081881a0612039c1810dba19b436b836907ea16dc07f4035803a02545688ab3162610340408b1680630d1400580351d06011c00e818500622b5454683110b6e04ca018c00b1d0600d40c2801d012a170c0188b13026a2a62018c00b1d0600d40c2801d13fa00742ea827f03c5002e0058e830061002e0b584f9011a2714018808d00e605ac00580990ade00aa04cc20b013102ce2b2802a813328742e183f70d4209fc09c835280e705ac046800709f227d4005803102d613e404683530cfe01cc2c48a1c80e709fc039408d94ce00c203ec27f041604e2018c00b02d601f427c8031011a02643388589143a09fc50c80738896170c1fb86a10ba62b1409c85f7040e082c3f987c70f3a43d427b84150822052404883a100e60d5c76840738d4a2b0c5588d95073e09f40df80730021023603e86dd0ab6460a018c07d011a342c03e808d05520d5c005816b09f2196404c856505f6052487a87c90f66284c01888ab035a03d413d4099800e27d2046c00b02d602342b384f90aca0264561812f1669026604c8ac7154e241c894877a81330fdc2258ac4811b1b742f2407d82d613e4046816b000e01f404c80b314ca2d2c27b8a5c816719b436f4099813215bc53e407d801605ac03e865308e61a84059811b006a159c2b789a915862ccc4838f170ef102ce005816b00fa023408d8a1c811b0234059802a811b0234059c5f1008e09fc36e811d007102360b5800b133609fc32d85cb0b860fdc239810b0ed21e1c3da89b10ca60c6c7a0838b035a143c71785528017025400580b3011a295455683630b122b740bd8a8f120e382c41690d302dd05ee10580951dea0ca40d681f911162b843ac836d0baa1b32046c08d001605ec2c4898882f7274c084c6dd008e0c440fc87f7000a00e41b18e80816705ac1a2808c80170254006800b006a02cc046c4f913ad002e15d8007139226cc084800b02f615bc27c808c82f719dc1ef83690315002e0bd84f915ce002c08d417b823e0c544eb4109936602540848ad90ade2b7418a816f81022b82005c9d30576047c37d836d0015042e3af87a1008e112c62484110b0e174c1d08565148212146ca40b3823e274a04cc00b14f1001e0b5816f09ea001a03cc4851de9001e0038079008e007437386dd164228f456b8b1d089639c474c87b50b0a1f5489f4007800e01e400e8099016629aa04cc01d000e02640598a52813313142388770800f026403c8047003a05ec2f88567006a1a6c1b48007155628ac0858ad2800f11c426280070d460a6c0c3818b8216046a0c3c471098a011c00e897b1472199c3c7417b803a011c04c89770cda007408d811f1ba22adc2c5810a813301e400e80b3013229b2059c3630009026600e8b1d15ae011c51e8095057606c404c8b21089609fc01c8e011bee338a04cc01d008e28f458e803500c22ae203cc047003a151c0bd8335013202cc0c38a3d0ade01e20c3c01d02f6026414d86a30a8e011c08d856f0aca28e451d8a2b03e6307a059c6dd05361a8c023801d147a2b5c3738b21030e15940f98b1e8133125c0bd83350132011c00e86e70dba2c8451e8ad714da09fc105836301662a7477a81ad11161d843fe8b8a8167082c13f8e030ef61f545c540998b96011c00e86a5230629b43368571034e1fdc04c80b2830f09fc3fa8b8a830b0074500417b803a05ec1ae8d830dba28020bdc01d157206045554171803a27f20b7c4fd02d5055e22785f2800f011c00e8157006a28ec0038b1a82af011c00e8a27000e2ad2082c6511f95034653d80d106fe0e0c67840ff8d46175c1058104803b007404a800d01fe395423184ef033d04fe10586a30bae111413f913f0b6e1fcc3fe87770eb60ffc37c87dd0676436c1fa83f907fa0e2415282a30dde15fa00ec13f06c613bc87b8047003a03fc25d815702de26d44f1831512e505be04a800d01fe007402390f7027e0d8c27f8157812a00344f38983138a28744cd85d7088a0b9c89f413f89de025400680ff0d8e165c270847b027e2f244f3413f812a2f1a091c1811365007609f836901fe43dc09182e109de0a34363801d03b608642c890de82470da40914141836e26b209fc0ff012a0d74006813f06da13fc4da413f812a003432a86a506d2048c1ae82e10ce603fc09d915d13ce11ec5e4413b8b56167c204840722e20ccc596848305a503fe27780fe80a711c4327805281ff050407f8d6b012a003487b813b138903fe87b8d6b01fe050409f81571ecd05ae04a800c82af)) (q (ReplayFast.packedGroup 6 0x37c1298987239a01041d1848e808347340a783a30e6e124c1c88af901f228fa007c13d055e1aac2ec853b083600ec01a867f0d3e0da40078dd507ee16fc40987e70f8a081c1a8814909b611bc5a4400f855e3c1400786cb00123c448428163024a010421f8b3d13a5021e01a85050aaa00240878efd055e206c40987c51aaa37641b48f110292438c09289e31e0a28cc007403b801200ec0aa81b902a500ee01d8087136905560c2815500750616418881b0f56353c4e341559dfa204c6aa836d1bb20024121857313a1054e4ef82431419043e28289b503722782043c0350012021c0929199055e186c08788310b72192440d8ea30faa0da42828f0513c627847d7800e821f14144ef403b8012090c0a989bd055e3bf44098d5500760da47828125210a003c0878a0e82a7002417188310c92054c0c281251381054e00482431062204c6aa8035055e00ec1b48f05001e049478881491062204c3e2881b0ae6438c51989d28077186c0048dd91b7e049450a403582a600ec0c8800902aa00d44fc415582a6192c01d8191001204942b289fd146227ea01ac8310e96206c4fd87d50ace15ac2b689fd059e0f8c01a415380120b0c1c9868901ca36bc265847b0d520b6427682b10c1e453a01dc009054200ec00440698b7e272a01dc64b05c63c4484281c102c60d642ec800f024a27f48108035887e0102004c6c9001a002435580351dfa206c40987ab1aaa05541578ba905ea02946ec83691e0a086c7888f0d210a3c54007815302c6263c03489cb10b627e42e2834903b61b5401d80630d9d01a6006816b00d227f20aac00d006a3bf44098d5502aa13e41d789a51fa227f20aacefd1026355427c8567009b27ec54589a4806b0024898800d00123bf44098d55066a00d46b3804d06de3f4454584ff08722052026c6c91cb500d60ad80099b6e003436480090366013436484f90069002600686c90d5211ec0da836905c20db433f853709fe26d42018d670bde06dc1c7804702361a4c0aa80b908f60af48b980d1001208ea0dbc16b22ba00120dacdd909fe3bf440d88130faa11a40da89e10ace278c7cc89c6836b11ec6b3804b029226fc0fb8e79135614dc4ca41b389f206444fd813d9bba3bf205bce630632266c18d89b10ce61a6432b8118814327442398b151e2101c61aa8004803f007c4ba800f130602dc27a8501001a01944b9401f803e16cc112856f12fd007e0078983003e01c4006401f801e260c05b86b9103219dc34e864b08e613dc4b98e1b20ba007c4b680a1008625f2050cecf01aa0a7c4b7401f801e43fc4c1400f92e216fc00f800f12ee0fdc35c81bd0aca204c4be8d550cc237648f0813d014225ba007c9710b7e06dc36481b3001a13b415080e501ce03744b7896b0292191c1b6800e803f06dc4bd8831102611a400f89730a0a06ec4bb800d09da0a8407280e712de25ac0a4836d1cf1007e0db86c9003e25dc0d9847b1c22003200fc97b036e0bd400f897d048604f40da401f836e1d2c00f813c837b17542ec897f0ac625f20ddc6c9036614144bb41b792e225d433186c90a0637544bb8507102606cc4b98469001a488c276896f22660db48f0814922e9007e00f897d036e25dc0dc896f09f20034092897f0b6602841fb8970837317645f741b7803e25f42ec86610d9206cc29b800d12d60494150864d0fb23acc4b7401f836e06e44bb86a90a6e11ec34482d90542046c00f82b10c1d06e60db82430a0a25ca0dbc6c9001a06cc27c8976836b25b433285670aca25fc4bd864921e106ce4c181b312da04f40da896b053219343328efd10362064409881f0afa1e843b38d550df203b47d88d75091214442bd8585082225c20dac983036625b4646865d12dd06ce2858983036605ac00284ff09fa25cc4ba8403195106ce4c181b309fa25d20d9c1b30cc2159c4be41b38a6e25ac27f89731ace077c898814912fa2dc44b740b792ee43fc05b41af82923a6a05bc96d01aa0434417883312de2b7c14f81af12e216fc6ea881b1032204c40f87a10ece11a437c9125046e052410787d11ace25ac4b9864d06363d040058263074e35dc05b8384835f25b406a896f10a625d20d5c5cd042a0ad410f81bd04b22da20d3c32707c1022635483270111067e2da82fc80a714e4029419988b20182088cd6510362064409875f0ece11a40888f96831f2104729418d8dc6071a0c5c9ad010227c40a08320830f19b43718dd082b3056423d828d09c2076c10c859f21bd061620d881b0fca1eac24b8de5137e15242ef84291b9a0d2c3ab889e81bb037406440778b82192c11691fd243e153403b905f074a1bba088c20b0b82073445a40ed85324532011c09502d5006e011801b02220c3205bc1ed016d02a6054834680231aa40fa8010800f001c076409f800e027a055c007015502a600380a882f7001c6684119800e04620b9c0071c7d05c6003887882df001c43a416b800e1bb209cc00713e504d600389e48267001c4d7412f800e27fa08fc007138504760038a168237001c1b34113800e2662085c00709e5042600389d481ff001c4c040f3800e284205bc0b71c5502661538eff1f66444a04ac329012a0d7c77f405d873a120c02e4095812a0b5426f809505aa0c9c68b809505aa124437085c907d618240b98ef2812b0ca41af8b42811b) (ReplayFast.packedGroup 6 0xdbc0268dbf023e20a43ea8a91003e030c1088279104e1dbc3b3829f06f60d7c089831b23e6194415f81cf035a34f407d4049806a0134099811f003a012406182790cca0dbc6df88290faa2a4400f88270ede0a7c1bd8005020a1a4c04982f301a2142c29385291a3a02f468d40c382660134061811e821f00742ea8f950b6a0422061c01d0cca0dbc14f87811b8101360458133006a007408f88870f060dbc02683850636044c1bd811d0bb2463c00f807b06be33c2026c01d0266047c14f803506de0dec13c808b023a17646ec918f1eca007c1038083018601346c2831b04960d7c0894105839e09e41088d3d012e3bca07dc097049903e6371815c806317c4018405583320152026c04d00a9010e0218054804b009402a4095812a0152060c5f1018100060008054815717c405540f7894a0152074d17d00a90396092805481c7080c02a40e19c26015206fc5a300a903668588054819b3e4c02a40c586920152061d1a100a902be1fd805481470e3c02a40a1a13a015204ec56f00a9024e2f8816a8117159c02a40878dc20152042c5e300a9020e2e480548103171402a407d8be2352203dc28b00a901be0ad80d5140205248f189d680db093c00440698cb2020a00dc67f003500ce1aa803280cf038407d405b8a72041202ac0811dfa204c234881910da21c402d83350c961a740368141135a3b1411b829f041a083c02a8a151d9e11cc23b84752129015603380690bda01b436d808100aa00c400489d30aca0274131406da1fe019a034c06700b60cd487f818a80cf020402a850b143a003c051406188e23f0a02dc81513fa015428589c109ea27c47b6826080b30ca404c4055801a015437180591cbe27c202cc055030e270437184970fee062a02ac0810c9628740078efd13e2204c281866308d227f428384ed00120a5491191330b5e2704453814922ea3aca027c5eb1a9501361b78827105a1dbc37c8be5070a073c13c8df08097029c071401d806a007200fc01f01fd010e02186eb000a014402680af009501360268059028a0212026c1250dd60014028804d13923bf440d87e50f56331c42588470a163464096804f0ade15d42b381d5018a3e844e789d11a8a332c69d91fb100e0152027c6eb00da019c027405182fa01aa026c6eb015e012c026806d00ce066c027c05b08b20972026c6eb015e012c2b785750aee075414880c31f421b4a025c6eb1a3200e41c18cc70087066c0454041801e27a2018c50b00960f1c6eb80cd102e11fc25c803102f63af40374035a1fe17b40278133021217b484e80810d4e05bc0b8811f06d600d4725800d08960104004846307ea04fc07f84f7025e37b43498043009a440c56280f2809b0034089831b1a0e373c0be84d080870364689831b0225010684e8081021217b4099811f006a392c006844b0cda0a7c35185b51c364174021811d0a7619a408a80f30cae010409783f708e6013407f80e90226194c309876b0f3e06b41f98eb8809b1a8c2da807c8083427404081090bda04cc08f80351c960034225866d1c364174021811d022a03cc32b86a708f6100c21b8c310786014407f811304fe04a201ac29f0d4604242f6909d01021a9c09c866b08e2040400684c509ea1e3c09780f30aca047427d8b8500121fcc2018777186200d201dc4f5001900d648380fe8017086410e8010801300244f380d5001500862f686da801700244f390ff0016262c00489e70bda04d4010800d1dfa204c234864b0d4e26d44d0885322a244944ec897302921f444ed910313be232c4e3400b826a00840068efd103e1be4409846910321dbc3b3881b0f42192c00489e7136a0a6c00590ff13420dac429823722a203b489284191aea16042c6820f01ee065c4e380350cd227842b289df11960eac7a98416806b0dac21e8f571e11002609a802100122f1a010c135006a268401089b5007619744f3403b806a00843718d8b1b223982010c035134204d401089e30c9646544098d5521a6061c4f34035826a00d401d89e71e22003c0ad813680770dd46c54035806a12844f34035936a0db401d89db008200d44c540418042278c09a80e513b2198c0b6403b8042278c09a89b5112225cc01a898b06520d7c087800f013100d609a8317001e2762010c9c7026a15bc90089de801f002400780c9004200d477e8505102626843e28d55110e0dbc0d486651b7a26d44c5858523f2438a01ac3af134a276c332864b0bba01a475140218012003c0648035004236dc0264021806a003c01086610a761b2434f864b08e63bf440c88131606355414b8dd915160da4170821b06a205248f1899e806b00240cc8061087e3bf440d87ab0faa15941678a0f1a9e274a010c00f135606a43258995228626fc34289d0801f00ec00780090486192c01a80a10076003c00482430042274201dc035010e00ec28289e0807700d428285650075008601a8505007600842b2810e8043002426580351baa1414020836d004200ec32b81250492052440d87a10f4e207c37c88190f661f542df83f70c2a090c4348a150c961754448819f12fa1aec03d83a1213e3c3c249848f1c7204ac1a68093071101ee51b80e2808326fc12189b4801f002401a850b0d3e14ec33081b9001e210c41f864b08e63bf440d88190f662c0c4d983f70b7e045c8f181a300f6))) (q (q (ReplayFast.packedGroup 6 0x225c1668e4d00121aec0224037800e006c8a1800b003e0d7c00280030d520cd41bd80930d2605e444b8036806b161c2c0800706c2063c00480650019006e3258006801701240038035001a002c00d800f0c96454427e89a28037001c0ec89b08017012400380350416002c007888110fa3bf440d87ab0ebe011c00d8369231a457c15282a3009606b44458077009d012e1948659000e003c77a80190126027408c401b800e00340078efd10321ecc40d875f0c96088c29b8a0109ee11cc004801b0742124c07a8b8d0aa22e5200dc329003619fc05c85ef0b820e7c0258027043a09cc13c860b045606b40488ef5171a05a413e400b85c601240038035001a082c19a864b1dfa206440e87b30f721bdc005836906da27d42388f21098a2f4c5fc86a900ba145421f81ff0776011c15d80691432199c75884a6808f0124003803504460cd4023899b012604440d8804e80bb001c325836904460e0430581ad029a011c0e98093009f0274509400b800e0b8c10585c1231a457c35b86230c3a05240278049133627d401a800d17a62fe436185ef0d52100c102863500160b9420180071dfa20643d9864b098a3c843dc881b0faa3ac44eb84a71ce20eec5098433010210fc15c404f806a00340038891104213f404589ee8093001c01a800d1dfa206c3ea864b22a2012402e8e62809301b402780350092082c003800d1dfa206c3ea875f0b82088c07b827f1116436c12781ad171a024407a818302ea34345c585f90a26329411f8c4a80db001c01a800d1dfa206c3ea875f0c964544024820b000a017403c808680bb001c2e0808704fe005c036404f800e192c8a88049066a11bc3118471061e46344d180cb06d2454a024c049000e192c8a890ff130901261118335000e00d400680470b82359440d88130faa11a47cb83690092021c13f824f009e0022024c369066a032c36d4035800e010c01a8d8b06d21b8c1118335000e09fc02386170cb21e146e7838506322a9201ac20b0446001c024804d04fe224450c80350006192c35a80050072454440d89b10ebe353486d8051076a0f141e0809107621b4c4eb4035809a00242eb8035009b010c0034049800e010c2aa82d1006b0484003401d800e003c001401184221aa4051808501c2037c0418f51034a04ec44980e8800f00d4003805d027232a400e801100ba04e400380490806101c204800902120ccc22185b501a603cc6a787ad234900460268335006a004408d821102260a6c00e836d000e1aa4024808b0146037c08e8407081204240048661066601747d681390f360394069800d238203ca02ec01102260074320804c806f2cb40514011806a01340038049003a14dc1af80ff00223c8c0a68d9b062a0272008c049000e14dc09c801d009a0db401b801109da015627e800c806f013401a835f01fe082c0248673000e1aa430384810292077419f9135037e1dec0d680f30f5616f448d4011800e012433986a90c0e120400582a7065214dc01a803700aa0b7489a8fb300ba00440d0831280ab1aa430384810016120c153853705aa06247e48313011a09a402e808f002100de026803506be03fc105804906520074048817f16622cbc04581ad023a04242ec85c3006d00d602680070d520124339801d006a044c29b8329054e181c0448ef5062612046d081ad011a0774008836900ba026408e826b04d209946ec82e5011e20a42d7809101361d7c55480fe806b013400e805506da00d202ac693000900d602a82bb009a001c024801d006a3f3479f8daf06e62e6409c80d31b5100d600280490c5e0ac4159809f006a0134003801d012602ac06e80bc80ab01340038049006a007402a82b105660c0c002809f01261a2405ec6410271027e02680070d520074045811d01fa007c19780a280ab001c02686a9003a0dcc002813908f6183a026c11f000e056c7888048800f0074026800701ca05ca003c04d025e012400e85d50212001c07f840d023e3c44842814900c643d40b987cb0faa44fc21f8163019d001e024800711ca047a003c211003a0db408485b5025e0fdc026803500921a7c23980071bca04743308dd91052209c41287d50f8e248c87a8113018e0d7c087864f01e5013609c812f0a060072024c035018a027c068804d01e604cc02480bd018a04e4238805506ee044a068c1330092013407980bd018a04e4238805501a2044a062c0bd01ca012406280d1803a003427c8c8d025d031605e804d01e60124099801d02260154239812f054200348ac805b89fe002202ac01d0cca1a7c400805b104a007c04180548187470400440bd803a04cc332836f1b7e20a43d5804d01e6353c084404d813a013407f801d14c604ca057c3ef0011015600e8fb10bba0024057840302e600d400e836f1bb2027c00380550239013605e804d0092173410a86ab006a050c0d580c50012030c8a080068187007427f800c817b0074099866506de36fc41387670092059c08982990636175402685cd072e09e485d81ad0ca60afa026c359009300d4099801d06de19941bd804d1b7e20a43f287d51522007c06182790422012407985cd017a15940e1811d049a10a40e78096817b007408f866506de36fc41686f910521f54548801f042209e4413876f0ece044c8f981cf012e194c0b04049809200d400e81330cca) (ReplayFast.packedGroup 6 0x272477e881b0f56353c2b289ec8023002c01080170022001c500836d003a27a4325866321e2010a005c0170042024c00680110016007c0098a01004602740154023800e03343684013802e008400880130016007c003802f001e008a010d0ff0025005e00987f7000e004400b8021009a17548f0866300820084003800b003e005c02685d523c2198433180130a0a002401289ef03c215b42b5805f07c6015c0604025801e001a010c0170042001c0288004804300445008017000a002c00f835f004227d4265801f000a0d7c29780b70a56066c0ce83b31a31008623c80070d3a266c326829b1d9a206488580b31431005e0088c070026004400b802f1336001c0068a011d9a204c3e280250042001419a800b003e1a741a9880f0056275c2e686f30b7e43d41fb803d080200c41998d3700c6195c0778cbd09c500c61b48337211a038a017c00d000e0db427c898f0c9a0a6c7a486610149009662180218022042a00bc00500160d7c00f4011800e005c0088f71102611a40098025001a13b401081e1005e0f248998e11029200d4058402f89da090c073803b02b10086012800d09da0084003801700223dc44098469002600bc01880051ad600fa017c0071ee220642d9829b0c9a00bc022c0070d3a28640f989f4807f13b407380bf0077052401ac3691cf100c600e8007002216cc00b864d000600be1b683170d5e27ba012c0110042142c04980050016007c10880170d52004c19a80250012100c2f78231046a44d40178d4d1ef60f1405a81dd014e0112017c0070b661934168802f031e1efc4eb402f8536001c3268a19062e0db402389ee804b001c7b8881b0faa3932010c007002e00447b8881b0faa004c33c87f706f21b8c817800d1c9a0022008c0130016007c010867906f201ec0084021800e009400b800b003e020c003864d04220fbc00484ff13ae16fc729881b0f42027484b8a12802f004c005801f066a001c00b8021005e03dc4cd8a45131237544098d550116041a017c537012900860268017802e001c8f288131aaa004c27680210942001c2d98335133629146df86110c3a198c74e911513190086009800b003e14dc1af8021000a0da400180591b7e37640984017800e00bc3258016805f004c005801f06d20db401780218d5214dc1af81a6802f001c8f2881308d21aa4009800b003e005c0a4833d0c3a43c4017853706be008419389f506f20f8200bc00d0026005c27e8021005f43fc4cd4021892e004c0058021003d005e00680130016007c00b853700430d7c00280890862008a00bc98d21fe359c02d899a8027002c00f80070036008400b836b053e46cc3d2803b0d66106474d881b1032204c0a487a10ece11a470182070b02161c2c6803109b20634006802f006a0fbc4c480091aee01d408183bb09f626343eb804900260282017c4691c06083c2c3858123661fcc3c2876d053e0dac34e831b1aea06540768f41005e0e1405d80db03da054439d87390eca0a1403081571eae1c0c01f82ea80931e844c4803507de00246bb84410122101406c40358b2e17348ad899300a62632018c03b021a001c00b801b0d66204c2348e03007646cc3f980210062028401a89888063005c003800b003600841b591b30f0a0a7c74d86b3102611a470185810b1a083c02491c30a1620643b3881b0f42106401d87f31aea03b40c9804b009e272405085ed1c9a1b6c004803113a219a4309404f8a224512025c0f50292024408581888093001c35988190ece206c3d0898f10b2217418d8d75032a03b47a083850176036c0f68f5302a21cdc4e5863d088e105201dc0070036005c8a1803b1de227d201dc01706d6001c00d91b30f0a450c010899b06360e1413c8d75017621f4440833506f61db414f800b003e125c01d8009008e2804024814b0d66206c40c88130f421d9c23482110bde0b0445a8e0304de049c0f6858d039e0bb417589d70cd239b450c819f0115012600d8007002e450c1b5829f1d3a16fc4eb4047835e359a01dc01706d6001c00d91b30f0a450c010899b06360e146ba80bb053e002c01d84d90192003477e8e9b1036206440987a10ece11a41608e0313ae036c2c08f531aed00ee20d801706d6001c00d91b30f0a450c010899b1aea064c40784cb0006114200bc021000e261400b89b1062e00de00789a2802f00844c28007014216cc7b88017103600243ea80f9235e0032012c04300190086005801f006e011c01089a50092268c2808009002e009401d4049806e00844d28047066a01cc00684f70012005c0504021800e006c01b80470d66204c23486590092268c2c987d1052e052419e836900410126024800d000e006c005801f006e1acc40c87b323da0e842ca89a91ce2267a024c101008f00dc00d800b003e0cd400382e11362003c4d186630a0643c44d28083000e47842ee8211015d00de00d800b003e0cd4003914306d600dc023837b06be001468f80030215011e005801f008e006c01b86a70bda440c1af8007053e214c0038005001a19b40438049139227a446589ec8093001c00686b310321a7436d804909ee11cc0048ecf0062283446589d0809327e44e5810b03a1011e005801f0dc603aa01bc0070036450c005801f06be0014001800d006e001c1af800523661fcc14f836b1d360524043869302f2)) (q (ReplayFast.packedGroup 5 0x2c00780090002001400989b6800300240078003000e010c006800109fa2632002c009001e004400180070086003406b809d003e13f40024009801e00240018007008600344fa84c5013a284c74f89d6801f001c0018043001a00240078efd10361e8400589c50022275c04e91590186284a008c003002a02740084015800e000c0218009001e301a008c009000200ac500400980060282002c007139200a44f640038012035400880050006024a002c0070002002406a8011133619347b888190ece00544d88f41053200141ac801f03a609fc50980390cae159403e80451cfe006200ac0090022001c0378f108023002406a8007002200540079131180d005600d8007002200348ca84fd102635548698036802317540048007001e006c8ca8fc50022204c00f8d5521a6451c0a34011800e00242ea8fc511ca007a004c007001600240068021138a13f400b4009800e000400589871ee2204c6aa8009133a434c00e4009800e000400589870c9a19cc00880ad09a6373c26589c5136e140c3318507137243c4004913300ce430c1b485ef1ad211ac078880d079a076c25e80268023002c25089c50baa001c00089871ee2206c3ea87e50c9a16cc00889bd0aca26fc33086af06d2005400f82110bea15640168279039e467c00440159ee2294440d4011800e000400589871ee2206c008921d003d004600584a1138a001c00089871ee2206c3ea85b3002a308c0084015801612844e285d5000e00044c389bf1a9a15b41f28d57087e0f8c0674011842217540038f7110361f543f287ab0c9a16cc33080151c9e1abc2ab854b005a10fc0e78369077606b400480970b41000600580010022007609189c480231b2400880010016001c00e899d05c2192c822401d8016000401289b70cc60044003864b0a06465487889b906d21aa40348253137d00460058001002227140038013002f003c4db4013800e010c02a401180420006000800706aa0014001801d00223234355803300fe004c4f4864b0cc643c41b48f87075d004e0038355000a00440008003003a16cc35c88131aaa140c86990851345004600380430003000406a809300e100061aa8001000a003400880131a52144465c401386aa0aa4756815f0d260b12008c013002e004433880a905e1005e00b80108043002c09140178016048c0058007001e2712009c0110026002c003801d001e27143fb8072802700441aa801d00090046008817d02ca05dc00280130d260ab2009c01102fa0014290810a8023002c0088c8d09da26dc4d9800d09fa06044e24011800e01ac085400b8022002c00b8007003a000c0dc850313de) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27345 : (runProg 6 (evenMask 217) (s27345,get4 s27345 0) p27345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h46 h47 h64 h78 h79 h87 h96 h102 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u111 := (R u47 Z2401 47)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27345 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3835,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1013 68),(R (R Z5035 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1909 117),(R Z6530 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u116 Z2897 116)⟩,⟨⟨(R u65 Z206 65),(R (R Z4119 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1200 32),(R Z5419 u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2126 121),Z7084,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u124 (R u116 Z3083 116) 124)⟩,⟨⟨(R Z490 u106 106),(R Z4483 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1377,Z5749,Z1377,Z1377⟩,⟨(R u47 Z2412 47),(R Z7681 u64 64),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3353⟩,⟨⟨(R u78 Z696 78),(R (R Z4919 u15 15) u79 79),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1614 32),Z6178,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u53 Z2725 53),Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R Z5076 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1985 47),Z6606,(R u47 Z1985 47),(R u47 Z1985 47)⟩,(R u57 Z2927 57)⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4184,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 Z1250 57),Z5493,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u47 Z2202 47),(R Z7387 u64 64),(R u47 Z2202 47),(R u47 Z2202 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z551 4),Z4600,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1405 32),Z5834,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2496,(R (R Z7740 u30 30) u64 64),Z2496,Z2496⟩,Z3415⟩,⟨⟨(R u1 Z814 1),(R (R Z4955 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z6290 u64 64),Z1712,Z1712⟩,(R u117 Z2745 117),Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4066 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,Z5186,Z1118,Z1118⟩,⟨Z2032,(R (R Z6698 u46 46) u64 64),Z2032,Z2032⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z361 68),Z4298,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1311 u30 30),Z5573,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2241 u111 111),(R Z7475 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3206⟩,⟨⟨(R u68 Z589 68),Z4668,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1472 u30 30),Z5974,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7829 u46 46) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3471⟩,⟨⟨Z901,(R (R Z4975 u15 15) u79 79),Z901,Z901⟩,⟨Z1797,Z6354,Z1797,Z1797⟩,(R u53 Z2762 53),Z3729⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4094 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1164 87),Z5382,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2076,(R Z6945 u64 64),Z2076,Z2076⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z415 65),Z4364,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,(R Z5692 u102 102),Z1340,Z1340⟩,⟨(R Z2342 u111 111),(R Z7545 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u78 Z680 78),Z4714,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1544,Z6074,Z1544,Z1544⟩,Z2665,Z3534⟩,⟨⟨(R u87 Z961 87),(R (R Z5007 u15 15) u79 79),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u68 Z1851 68),Z6450,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2835 117),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1030 53),(R (R Z5040 u15 15) u79 79),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1917 117),(R Z6542 u30 30),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u116 Z2903 116)⟩,⟨⟨(R u65 Z214 65),Z4132,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1211 87),Z5429,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u42 Z2145 42),(R Z7131 u30 30),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u124 Z3091 124)⟩,⟨⟨Z517,(R Z4498 u102 102),Z517,Z517⟩,⟨Z1386,Z5795,Z1386,Z1386⟩,⟨(R u47 (R Z2426 u15 15) 47),(R (R Z7696 u30 30) u64 64),(R u47 (R Z2426 u15 15) 47),(R u47 (R Z2426 u15 15) 47)⟩,Z3372⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4940 u15 15) u79 79) u102 102),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6194 u30 30),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u53 Z2732 53),Z3619⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R Z1098 u30 30),Z5114,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2004,(R Z6628 u64 64),Z2004,Z2004⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z329 u79 79),Z4254,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1268 121),Z5508,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,(R Z7430 u46 46),Z2217,Z2217⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z560 4),Z4620,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1424 124),Z5842,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2500,(R (R Z7755 u30 30) u46 46),Z2500,Z2500⟩,Z3422⟩,⟨⟨(R u65 Z851 65),(R (R Z4960 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u42 Z1726 42),Z6302,(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u117 Z2750 117),Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4074 u15 15) u79 79) u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,Z5321,Z1123,Z1123⟩,⟨Z2042,Z6742,Z2042,Z2042⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z371 68),Z4312,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1319,Z5586,Z1319,Z1319⟩,⟨(R Z2267 u60 60),(R Z7502 u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3211⟩,⟨⟨Z599,Z4672,Z599,Z599⟩,⟨Z1479,Z5998,Z1479,Z1479⟩,(R Z2581 u52 52),Z3489⟩,⟨⟨Z914,(R (R (R Z4993 u15 15) u79 79) u102 102),Z914,Z914⟩,⟨Z1813,Z6370,Z1813,Z1813⟩,(R u117 Z2783 117),Z3737⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4103 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1172 87),Z5390,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R Z2080 u102 102),(R Z6991 u64 64),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z424 65),Z4398,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5719,Z1358,Z1358⟩,⟨(R Z2347 u111 111),(R (R Z7596 u30 30) u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u78 Z684 78),Z4732,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1553,Z6110,Z1553,Z1553⟩,(R u116 Z2699 116),Z3568⟩,⟨⟨(R u4 Z976 4),(R (R Z5021 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),Z6474,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 (R u87 Z2845 87) 117),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5045 u15 15) u79 79),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z1945 u46 46),(R (R Z6566 u30 30) u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2914 57)⟩,⟨⟨Z228,Z4146,Z228,Z228⟩,⟨Z1221,(R Z5453 u102 102),Z1221,Z1221⟩,⟨(R (R u42 Z2159 42) u46 46),(R (R Z7169 u46 46) u64 64),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨Z535,Z4520,Z535,Z535⟩,⟨Z1390,Z5818,Z1390,Z1390⟩,⟨(R u47 Z2463 47),Z7718,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3380⟩,⟨⟨(R u78 Z704 78),(R (R Z4945 u15 15) u79 79),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1680,Z6214,Z1680,Z1680⟩,(R u117 Z2737 117),Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4050 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1104,(R Z5137 u102 102),Z1104,Z1104⟩,⟨Z2016,(R Z6652 u64 64),Z2016,Z2016⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z340 4),Z4272,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1276 121),Z5541,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,Z7439,Z2225,Z2225⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u4 Z566 4),Z4630,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1436 124),Z5852,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2504 u111 111),(R (R (R Z7765 u30 30) u46 46) u64 64),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3430⟩,⟨⟨Z882,(R (R Z4965 u15 15) u79 79),Z882,Z882⟩,⟨(R (R Z1760 u102 102) u106 106),Z6318,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u53 Z2754 53),Z3707⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4080 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,Z5339,Z1127,Z1127⟩,⟨Z2052,(R Z6852 u46 46),Z2052,Z2052⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z378 68),Z4328,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,(R Z5680 u102 102),Z1328,Z1328⟩,⟨(R u124 Z2278 124),(R Z7511 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3246⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4686,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1499,(R Z6014 u46 46),Z1499,Z1499⟩,(R u116 Z2602 116),Z3498⟩,⟨⟨Z926,(R (R (R Z4997 u15 15) u79 79) u102 102),Z926,Z926⟩,⟨Z1818,(R Z6398 u64 64),Z1818,Z1818⟩,(R Z2805 u102 102),Z3753⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4107 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1178 87),Z5398,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7018 u46 46),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u65 Z431 65),Z4416,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1366,Z5728,Z1366,Z1366⟩,⟨(R u78 Z2390 78),(R Z7643 u30 30),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3321⟩,⟨⟨(R u78 Z688 78),(R (R (R Z4909 u15 15) u79 79) u102 102),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1566,Z6134,Z1566,Z1566⟩,(R u124 (R u116 Z2706 116) 124),Z3581⟩,⟨⟨(R u4 Z987 4),(R (R Z5025 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z6491 u64 64),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,Z2859,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5050 u15 15) u79 79),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1950 u46 46),(R Z6597 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z2920 57)⟩,⟨⟨Z257,Z4166,Z257,Z257⟩,⟨(R u57 Z1239 57),Z5481,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2194 47),(R Z7282 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u124 Z3101 124)⟩,⟨⟨(R Z544 u79 79),Z4538,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1394,Z5823,Z1394,Z1394⟩,⟨Z2492,(R (R Z7729 u46 46) u64 64),Z2492,Z2492⟩,Z3386⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4950 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1698 65),Z6262,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2741 117),Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4060 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,Z5167,Z1114,Z1114⟩,⟨(R Z2027 u111 111),(R Z6672 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z347 4),Z4290,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1282,Z5565,Z1282,Z1282⟩,⟨(R Z2237 u111 111),(R (R Z7449 u30 30) u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R u68 Z581 68),Z4646,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1464,Z5954,Z1464,Z1464⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7807 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3446⟩,⟨⟨Z892,(R (R Z4971 u15 15) u79 79),Z892,Z892⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6334 u46 46),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u53 Z2758 53),Z3719⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4089 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1160 87),(R Z5362 u102 102),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2064,(R Z6900 u64 64),Z2064,Z2064⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u1 Z389 1),Z4350,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,(R Z5687 u102 102),Z1336,Z1336⟩,⟨Z2295,(R Z7525 u30 30),Z2295,Z2295⟩,(R Z3261 u111 111)⟩,⟨⟨(R u78 Z634 78),Z4702,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1534 78),Z6042,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R Z2635 u52 52),Z3527⟩,⟨⟨(R u87 Z948 87),(R (R Z5003 u15 15) u79 79),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1831 4),Z6422,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2817 53),Z3763⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4115 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,Z5407,Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z7030 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u42 Z456 42),(R Z4470 u102 102),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1372,Z5736,Z1372,Z1372⟩,⟨(R u47 Z2404 47),Z7661,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3339⟩,⟨⟨(R u78 Z692 78),(R (R Z4914 u15 15) u79 79),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u87 Z1597 87),(R Z6154 u46 46),(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R u116 Z2715 116),Z3593⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R (R Z5030 u15 15) u79 79),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u53 Z1883 53),Z6502,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R (R Z2884 u52 52) u64 64),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R Z5036 u15 15) u79 79),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u117 Z1911 117),(R Z6532 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2899⟩,⟨⟨(R u65 Z207 65),(R (R Z4120 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1202 32),Z5420,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2128 121),(R Z7117 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u124 (R u116 Z3086 116) 124)⟩,⟨⟨Z493,(R Z4486 u102 102),Z493,Z493⟩,⟨Z1379,Z5752,Z1379,Z1379⟩,⟨(R u47 Z2413 47),(R (R Z7684 u46 46) u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3355⟩,⟨⟨(R u78 Z697 78),(R (R Z4920 u15 15) u79 79),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1623 32),Z6182,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2726 53),Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5087,Z1076,Z1076⟩,⟨(R u47 Z1986 47),Z6610,(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z303 u15 15),Z4186,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1253 57),Z5498,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u47 Z2207 47),(R (R Z7394 u46 46) u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z554 4),Z4606,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1406 32),Z5837,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2497,(R (R Z7744 u30 30) u46 46),Z2497,Z2497⟩,Z3417⟩,⟨⟨(R u1 Z828 1),(R (R Z4957 u15 15) u79 79),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u42 Z1717 42),(R Z6292 u64 64),(R u42 Z1717 42),(R u42 Z1717 42)⟩,(R u117 Z2747 117),Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4067 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,Z5192,Z1119,Z1119⟩,⟨Z2033,(R (R Z6700 u46 46) u64 64),Z2033,Z2033⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z365 68),Z4300,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1313 u30 30),Z5576,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2242,(R Z7478 u64 64),Z2242,Z2242⟩,Z3207⟩,⟨⟨(R u68 Z590 68),Z4669,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1473,Z5982,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7833 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3472⟩,⟨⟨Z908,(R (R Z4977 u15 15) u79 79),Z908,Z908⟩,⟨Z1802,Z6358,Z1802,Z1802⟩,(R u53 Z2763 53),Z3732⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4096 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1165 87),Z5383,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2077 u102 102),(R Z6958 u64 64),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z418 65),Z4366,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5697 u102 102),Z1341,Z1341⟩,⟨(R Z2344 u111 111),(R Z7556 u64 64),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u78 Z681 78),Z4719,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1545 78),Z6078,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u116 Z2693 116),Z3548⟩,⟨⟨Z967,(R (R Z5008 u15 15) u79 79),Z967,Z967⟩,⟨(R u68 Z1853 68),(R Z6454 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 (R u87 Z2836 87) 117),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),(R (R Z5041 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1919 u102 102),(R Z6546 u30 30),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u116 Z2904 116)⟩,⟨⟨(R u65 Z218 65),Z4134,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1212 87),Z5430,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u42 Z2150 42),(R (R Z7136 u30 30) u64 64),(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u124 (R u116 Z3092 116) 124)⟩,⟨⟨Z522,(R Z4506 u102 102),Z522,Z522⟩,⟨Z1387,Z5800,Z1387,Z1387⟩,⟨Z2454,(R Z7701 u46 46),Z2454,Z2454⟩,Z3373⟩,⟨⟨(R u78 Z701 78),(R (R Z4941 u15 15) u79 79),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6202,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,(R u53 Z2734 53),Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3885,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1100 u30 30),(R Z5130 u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2007,Z6634,Z2007,Z2007⟩,(R u121 Z2932 121)⟩,⟨⟨Z334,Z4258,Z334,Z334⟩,⟨(R u121 Z1270 121),(R Z5524 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,(R Z7433 u64 64),Z2219,Z2219⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z561 4),Z4624,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1429 124),Z5845,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2501 u111 111),(R (R Z7758 u30 30) u64 64),(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3424⟩,⟨⟨Z859,(R (R Z4961 u15 15) u79 79),Z859,Z859⟩,⟨(R u42 Z1729 42),Z6306,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u117 Z2751 117),Z3691⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z4075 u15 15) u79 79) u102 102),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1124,Z5323,Z1124,Z1124⟩,⟨Z2044,(R Z6789 u46 46),Z2044,Z2044⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u68 Z372 68),Z4314,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1320,(R Z5655 u102 102),Z1320,Z1320⟩,⟨(R u124 Z2274 124),Z7504,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u47 Z3231 47)⟩,⟨⟨Z618,Z4674,Z618,Z618⟩,⟨Z1495,Z6002,Z1495,Z1495⟩,(R Z2582 u52 52),Z3491⟩,⟨⟨Z915,(R (R (R Z4994 u15 15) u79 79) u102 102),Z915,Z915⟩,⟨Z1814,Z6378,Z1814,Z1814⟩,(R u117 Z2784 117),Z3738⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4104 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1173 87),Z5391,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2081,(R (R Z7000 u30 30) u64 64),Z2081,Z2081⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z427 65),Z4402,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1362,Z5723,Z1362,Z1362⟩,⟨Z2377,(R (R Z7629 u46 46) u64 64),Z2377,Z2377⟩,(R u124 Z3307 124)⟩,⟨⟨(R u78 Z685 78),(R (R Z4905 u15 15) u79 79),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1554 32),Z6118,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u124 (R u116 Z2700 116) 124),Z3570⟩,⟨⟨(R u4 Z978 4),(R (R Z5022 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z6478 u46 46),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u117 Z2846 117),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R (R Z5046 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1946 u46 46),(R (R Z6568 u30 30) u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z249 u14 14),Z4154,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1224,Z5456,Z1224,Z1224⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z7237 u64 64),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨(R Z540 u79 79),Z4524,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1391,Z5819,Z1391,Z1391⟩,⟨Z2472,(R Z7719 u46 46),Z2472,Z2472⟩,Z3382⟩,⟨⟨Z758,(R (R Z4946 u15 15) u79 79),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z6218 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2738 117),Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4051 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,Z5147,Z1105,Z1105⟩,⟨(R Z2024 u111 111),Z6654,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z341 4),Z4280,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1277 121),Z5559,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R Z7443 u64 64),Z2230,Z2230⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u68 Z574 68),Z4634,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1441 u96 96),Z5856,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2505 u111 111),(R Z7778 u46 46),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3441⟩,⟨⟨Z885,(R (R (R Z4967 u15 15) u79 79) u102 102),Z885,Z885⟩,⟨(R Z1761 u102 102),Z6322,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u53 Z2755 53),Z3710⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4086 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1128,(R Z5355 u102 102),Z1128,Z1128⟩,⟨Z2055,(R Z6870 u46 46),Z2055,Z2055⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u68 Z379 68),Z4338,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,(R Z5681 u102 102),Z1330,Z1330⟩,⟨(R u124 Z2285 124),Z7514,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u78 Z631 78),Z4690,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1531,(R Z6026 u64 64),Z1531,Z1531⟩,Z2611,Z3501⟩,⟨⟨(R Z938 u23 23),(R (R (R Z4998 u15 15) u79 79) u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1822 4),Z6406,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2807 53),Z3754⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4108 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1179 87),Z5399,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7021 u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z436,Z4418,Z436,Z436⟩,⟨Z1367,Z5730,Z1367,Z1367⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7646 u30 30),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3323⟩,⟨⟨(R u78 Z689 78),(R (R Z4910 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u87 Z1590 87),Z6138,(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u124 (R u116 Z2707 116) 124),Z3583⟩,⟨⟨(R u68 Z999 68),(R (R Z5027 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R Z6492 u64 64),Z1871,Z1871⟩,(R (R Z2880 u52 52) u64 64),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5052 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1977,(R Z6598 u64 64),Z1977,Z1977⟩,(R u57 Z2921 57)⟩,⟨⟨(R u78 Z262 78),Z4170,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1242 57),Z5482,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2195 47),(R (R Z7289 u46 46) u64 64),(R u47 Z2195 47),(R u47 Z2195 47)⟩,Z3105⟩,⟨⟨(R Z545 u79 79),Z4546,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1395 32),Z5824,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2493,(R Z7735 u30 30),Z2493,Z2493⟩,Z3390⟩,⟨⟨(R u78 Z797 78),(R (R Z4951 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1700 65),Z6270,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2742 117),Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4062 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1115,Z5168,Z1115,Z1115⟩,⟨(R Z2028 u111 111),(R Z6674 u46 46),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z351 4),Z4292,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,Z5566,Z1288,Z1288⟩,⟨(R Z2238 u111 111),(R (R Z7452 u30 30) u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3200⟩,⟨⟨(R u68 Z583 68),Z4648,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1469 u30 30),Z5958,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7814 u46 46) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3447⟩,⟨⟨Z895,(R (R Z4972 u15 15) u79 79),Z895,Z895⟩,⟨Z1765,(R Z6346 u64 64),Z1765,Z1765⟩,(R u53 Z2759 53),Z3725⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4090 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1161 87),Z5366,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2065,(R Z6916 u64 64),Z2065,Z2065⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z392 1),Z4352,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,(R Z5688 u102 102),Z1337,Z1337⟩,⟨(R Z2320 u46 46),(R (R Z7530 u30 30) u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u78 Z635 78),Z4704,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1535,Z6054,Z1535,Z1535⟩,Z2639,Z3528⟩,⟨⟨(R u87 Z954 87),(R (R Z5004 u15 15) u79 79),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1833 4),Z6430,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2818 53),Z3775⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z4116 u15 15) u79 79),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u32 Z1193 32),Z5411,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2121 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z461 u14 14),(R Z4480 u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1373,Z5737,Z1373,Z1373⟩,⟨(R u47 Z2406 47),(R Z7666 u64 64),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3341⟩,⟨⟨(R u78 Z693 78),(R (R Z4915 u15 15) u79 79),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6166 u64 64),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u53 Z2721 53),Z3594⟩,⟨⟨(R u68 Z1008 68),(R (R Z5031 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),Z6510,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R Z2885 u52 52) u64 64),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3839,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z5037 u15 15) u79 79),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u117 Z1913 117),(R Z6534 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2901⟩,⟨⟨(R u65 Z208 65),Z4126,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1205 u23 23),Z5424,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2131 u106 106),(R Z7124 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u124 (R u116 Z3089 116) 124)⟩,⟨⟨(R Z514 u15 15),(R Z4490 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1381,Z5789,Z1381,Z1381⟩,⟨(R u47 Z2415 47),(R Z7688 u30 30),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3357⟩,⟨⟨(R u78 Z698 78),(R (R Z4937 u15 15) u79 79),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6186,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u53 Z2728 53),Z3615⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z5101,Z1082,Z1082⟩,⟨(R u47 Z1995 47),(R Z6614 u46 46),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u87 Z317 87),Z4187,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u57 Z1254 57),Z5502,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u47 Z2208 47),(R Z7407 u46 46),(R u47 Z2208 47),(R u47 Z2208 47)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z555 4),Z4614,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1418 u60 60),Z5838,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2498,(R (R Z7747 u30 30) u64 64),Z2498,Z2498⟩,Z3418⟩,⟨⟨(R u65 Z840 65),(R (R Z4958 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1720 42),Z6294,(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u117 Z2748 117),Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4068 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1120,(R Z5315 u102 102),Z1120,Z1120⟩,⟨Z2038,(R Z6730 u64 64),Z2038,Z2038⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z366 68),Z4306,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1315,Z5580,Z1315,Z1315⟩,⟨(R u42 Z2243 42),(R Z7479 u46 46),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3208⟩,⟨⟨(R u68 Z592 68),Z4670,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1474,Z5986,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7839 u46 46) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3475⟩,⟨⟨Z911,(R (R Z4978 u15 15) u79 79),Z911,Z911⟩,⟨Z1803,(R Z6362 u30 30),Z1803,Z1803⟩,(R u117 Z2780 117),Z3733⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4098 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1166 87),Z5386,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R Z2078 u102 102),(R Z6970 u64 64),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z421 65),Z4368,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1346,(R Z5703 u102 102),Z1346,Z1346⟩,⟨(R Z2345 u111 111),(R (R Z7563 u46 46) u64 64),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3298⟩,⟨⟨(R u78 Z682 78),Z4730,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1546 78),(R Z6098 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u124 (R u116 Z2694 116) 124),Z3550⟩,⟨⟨Z970,(R (R Z5010 u15 15) u79 79),Z970,Z970⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6462,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u117 Z2843 117),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1041 53),(R (R Z5042 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1928,(R Z6550 u30 30),Z1928,Z1928⟩,Z2905⟩,⟨⟨(R u65 Z219 65),Z4136,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1215 87),(R Z5446 u102 102),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u42 Z2151 42),(R Z7141 u46 46),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u124 (R u116 Z3093 116) 124)⟩,⟨⟨Z523,(R Z4510 u102 102),Z523,Z523⟩,⟨Z1388,Z5816,Z1388,Z1388⟩,⟨(R u47 Z2459 47),(R Z7704 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3375⟩,⟨⟨(R u78 Z702 78),(R (R Z4943 u15 15) u79 79),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1659,Z6206,Z1659,Z1659⟩,(R u53 Z2735 53),Z3627⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3886,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1101 u30 30),(R Z5131 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2010,(R Z6638 u46 46),Z2010,Z2010⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z335 4),(R Z4266 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z5525 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R Z7434 u30 30),Z2223,Z2223⟩,Z3158⟩,⟨⟨(R u4 Z563 4),Z4626,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1430 124),Z5846,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2502 u111 111),(R (R Z7759 u30 30) u46 46),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3425⟩,⟨⟨Z864,(R (R Z4962 u15 15) u79 79),Z864,Z864⟩,⟨Z1735,(R Z6310 u30 30),Z1735,Z1735⟩,(R u117 Z2752 117),Z3692⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4076 u15 15) u79 79) u102 102),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1125,Z5326,Z1125,Z1125⟩,⟨Z2046,(R Z6828 u64 64),Z2046,Z2046⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z373 68),Z4316,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,(R Z5657 u102 102),Z1325,Z1325⟩,⟨Z2275,Z7507,Z2275,Z2275⟩,(R Z3233 u64 64)⟩,⟨⟨Z619,Z4676,Z619,Z619⟩,⟨Z1497,Z6006,Z1497,Z1497⟩,Z2585,Z3493⟩,⟨⟨Z916,(R (R (R Z4995 u15 15) u79 79) u102 102),Z916,Z916⟩,⟨Z1815,Z6382,Z1815,Z1815⟩,(R u117 Z2786 117),Z3739⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4105 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1176 87),Z5396,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2082 u102 102),(R Z7005 u46 46),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u65 Z428 65),Z4406,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1363,Z5725,Z1363,Z1363⟩,⟨(R u78 Z2378 78),(R Z7633 u30 30),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u78 Z686 78),(R (R Z4906 u15 15) u79 79),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1557 32),Z6122,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u124 (R u116 Z2701 116) 124),Z3574⟩,⟨⟨(R u4 Z982 4),(R (R Z5023 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),(R Z6489 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 (R u87 Z2847 87) 117),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R (R Z5047 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1948 u46 46),Z6570,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z250 u14 14),Z4158,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1234 u96 96),Z5457,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R u42 Z2162 42) u46 46),(R (R Z7256 u30 30) u64 64),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,(R u124 Z3097 124)⟩,⟨⟨(R Z541 u79 79),Z4528,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1392,Z5821,Z1392,Z1392⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7722 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3384⟩,⟨⟨(R u32 Z777 32),(R (R Z4947 u15 15) u79 79),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1692 65),(R Z6232 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2739 117),Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4058 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1107,Z5163,Z1107,Z1107⟩,⟨(R Z2025 u111 111),(R Z6658 u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z345 4),Z4286,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),Z5560,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R Z7444 u30 30),Z2235,Z2235⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u68 Z577 68),Z4642,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,Z5859,Z1447,Z1447⟩,⟨Z2506,(R Z7790 u64 64),Z2506,Z2506⟩,Z3443⟩,⟨⟨Z887,(R (R Z4968 u15 15) u79 79),Z887,Z887⟩,⟨(R Z1762 u106 106),Z6326,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2756 53),Z3712⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4087 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1157 87),(R Z5356 u102 102),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2056,(R Z6873 u64 64),Z2056,Z2056⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z384,Z4340,Z384,Z384⟩,⟨Z1331,(R Z5683 u102 102),Z1331,Z1331⟩,⟨(R u124 Z2287 124),(R Z7521 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3259⟩,⟨⟨(R u78 Z632 78),Z4692,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1532 78),(R Z6028 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2613,Z3505⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5000 u15 15) u79 79) u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1825 4),(R Z6410 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2808 53),Z3756⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4113 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1180 87),Z5401,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z7023 u46 46),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R u121 Z3036 121)⟩,⟨⟨Z440,Z4419,Z440,Z440⟩,⟨Z1368,Z5731,Z1368,Z1368⟩,⟨(R u47 Z2402 47),(R (R Z7651 u30 30) u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3331⟩,⟨⟨(R u78 Z690 78),(R (R Z4912 u15 15) u79 79),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1592,Z6146,Z1592,Z1592⟩,(R u124 (R u116 Z2709 116) 124),Z3589⟩,⟨⟨(R u68 Z1002 68),(R (R Z5028 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),(R Z6494 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R Z2881 u52 52) u64 64),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5053 u15 15) u79 79),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u47 Z1982 47),(R Z6600 u64 64),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u78 Z268 78),Z4174,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1244 57),Z5487,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u47 Z2196 47),(R Z7342 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z546,Z4552,Z546,Z546⟩,⟨Z1396,Z5827,Z1396,Z1396⟩,⟨Z2494,(R Z7736 u30 30),Z2494,Z2494⟩,Z3412⟩,⟨⟨(R u78 Z799 78),(R (R Z4952 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1703 65),Z6274,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2743 117),Z3672⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4064 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1116,Z5171,Z1116,Z1116⟩,⟨(R Z2029 u111 111),(R Z6686 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z352 4),Z4294,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,Z5570,Z1302,Z1302⟩,⟨Z2239,(R Z7457 u46 46),Z2239,Z2239⟩,Z3204⟩,⟨⟨(R u68 Z586 68),Z4650,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1470 u30 30),Z5962,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7819 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3469⟩,⟨⟨Z897,(R (R Z4973 u15 15) u79 79),Z897,Z897⟩,⟨Z1782,(R Z6348 u64 64),Z1782,Z1782⟩,(R u53 Z2760 53),Z3726⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4091 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1162 87),Z5369,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2066,(R Z6931 u64 64),Z2066,Z2066⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z398 1),Z4354,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,(R Z5689 u102 102),Z1338,Z1338⟩,⟨Z2328,(R Z7535 u46 46),Z2328,Z2328⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z651 u79 79),Z4706,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u78 Z1536 78),(R Z6062 u30 30),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u116 Z2649 116),Z3530⟩,⟨⟨(R u87 Z956 87),(R (R Z5005 u15 15) u79 79),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1836 4),(R Z6446 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2820 53),Z3776⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z4117 u15 15) u79 79),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u32 Z1196 32),Z5414,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2123 121),Z7076,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z472 78),(R Z4481 u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1374,Z5742,Z1374,Z1374⟩,⟨(R u47 Z2407 47),(R Z7672 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3351⟩,⟨⟨(R u78 Z694 78),(R (R Z4916 u15 15) u79 79),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1611 32),(R Z6168 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2722 53),Z3595⟩,⟨⟨(R u68 Z1010 68),(R (R Z5032 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1887 53),Z6514,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u116 Z2891 116),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z5038 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u117 Z1914 117),(R Z6538 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u116 Z2902 116)⟩,⟨⟨(R u65 Z212 65),Z4130,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1209 87),Z5427,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u42 Z2138 42),(R Z7128 u30 30),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u124 Z3090 124)⟩,⟨⟨(R Z515 u15 15),(R Z4494 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1384,Z5794,Z1384,Z1384⟩,⟨(R u47 Z2418 47),(R Z7691 u30 30),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3359⟩,⟨⟨(R u78 Z699 78),(R (R Z4938 u15 15) u79 79),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6190,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R u53 Z2729 53),Z3617⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,Z5107,Z1088,Z1088⟩,⟨Z2000,(R Z6626 u64 64),Z2000,Z2000⟩,(R u121 Z2930 121)⟩,⟨⟨(R u87 Z323 87),Z4188,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u121 Z1265 121),Z5505,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2213,(R Z7424 u30 30),Z2213,Z2213⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z557 4),Z4616,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1423,Z5841,Z1423,Z1423⟩,⟨Z2499,(R (R Z7753 u30 30) u64 64),Z2499,Z2499⟩,Z3420⟩,⟨⟨(R u65 Z845 65),(R (R Z4959 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1723 42),Z6298,(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u117 Z2749 117),Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4073 u15 15) u79 79) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1121,Z5320,Z1121,Z1121⟩,⟨Z2041,Z6733,Z2041,Z2041⟩,Z2946⟩,⟨⟨(R u68 Z367 68),Z4310,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,Z5583,Z1317,Z1317⟩,⟨(R u42 Z2253 42),(R (R Z7485 u46 46) u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3209⟩,⟨⟨Z595,Z4671,Z595,Z595⟩,⟨Z1476,(R Z5990 u30 30),Z1476,Z1476⟩,⟨Z2560,(R (R Z7845 u46 46) u64 64),Z2560,Z2560⟩,Z3488⟩,⟨⟨Z913,(R (R (R Z4991 u15 15) u79 79) u102 102),Z913,Z913⟩,⟨Z1808,(R Z6364 u30 30),Z1808,Z1808⟩,(R u117 Z2781 117),Z3735⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4102 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1169 87),Z5388,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2079 u102 102),(R Z6981 u64 64),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z422 65),(R Z4374 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,(R Z5704 u102 102),Z1349,Z1349⟩,⟨Z2346,(R Z7577 u64 64),Z2346,Z2346⟩,(R u124 Z3301 124)⟩,⟨⟨(R u78 Z683 78),Z4731,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1548 u96 96),(R Z6100 u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u124 (R u116 Z2697 116) 124),Z3566⟩,⟨⟨(R u4 Z973 4),(R (R Z5011 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),Z6470,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2844 117),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1043 53),(R (R Z5043 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1937,(R (R Z6554 u30 30) u46 46),Z1937,Z1937⟩,Z2909⟩,⟨⟨Z225,(R Z4142 u102 102),Z225,Z225⟩,⟨(R u87 Z1218 87),(R Z5447 u102 102),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z7162 u64 64),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R u124 Z3094 124)⟩,⟨⟨Z529,(R Z4512 u102 102),Z529,Z529⟩,⟨Z1389,Z5817,Z1389,Z1389⟩,⟨(R u47 Z2461 47),(R Z7708 u46 46),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3376⟩,⟨⟨(R u78 Z703 78),(R (R Z4944 u15 15) u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u1 Z1663 1),Z6210,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2736 53),Z3629⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4049 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,(R Z5134 u102 102),Z1103,Z1103⟩,⟨Z2013,(R Z6650 u64 64),Z2013,Z2013⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z339 4),(R Z4268 u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1274 121),Z5534,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z7438,Z2224,Z2224⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z564 4),Z4628,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1435 124),Z5849,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2503 u111 111),(R (R Z7762 u30 30) u64 64),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3427⟩,⟨⟨Z879,(R (R Z4964 u15 15) u79 79),Z879,Z879⟩,⟨Z1741,Z6314,Z1741,Z1741⟩,Z2753,Z3696⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4078 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1126,Z5333,Z1126,Z1126⟩,⟨Z2047,(R (R Z6847 u30 30) u64 64),Z2047,Z2047⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u68 Z377 68),(R Z4322 u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,(R Z5662 u102 102),Z1326,Z1326⟩,⟨(R u124 Z2276 124),(R Z7508 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3244⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4678,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1498,Z6010,Z1498,Z1498⟩,(R u116 Z2601 116),Z3495⟩,⟨⟨Z917,(R (R (R Z4996 u15 15) u79 79) u102 102),Z917,Z917⟩,⟨Z1816,(R Z6386 u46 46),Z1816,Z1816⟩,(R u117 Z2788 117),Z3750⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4106 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1177 87),Z5397,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2083,(R Z7015 u64 64),Z2083,Z2083⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u65 Z430 65),Z4414,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1364,Z5726,Z1364,Z1364⟩,⟨(R u78 Z2384 78),(R Z7642 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3317⟩,⟨⟨(R u78 Z687 78),(R (R Z4907 u15 15) u79 79),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1560 32),(R Z6130 u30 30),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u124 (R u116 Z2703 116) 124),Z3575⟩,⟨⟨(R u4 Z984 4),(R (R Z5024 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z6490 u64 64),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u117 (R u87 Z2848 87) 117),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1059 117),(R (R Z5049 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1949 u46 46),Z6582,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z254 u14 14),Z4162,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1235,Z5463,Z1235,Z1235⟩,⟨Z2189,(R Z7261 u46 46),Z2189,Z2189⟩,(R u124 (R u116 Z3098 116) 124)⟩,⟨⟨Z543,Z4532,Z543,Z543⟩,⟨Z1393,Z5822,Z1393,Z1393⟩,⟨Z2491,(R Z7723 u46 46),Z2491,Z2491⟩,Z3385⟩,⟨⟨(R u32 Z778 32),(R (R Z4948 u15 15) u79 79),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1694 65),(R Z6254 u30 30),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2740 117),Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4059 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1113,Z5165,Z1113,Z1113⟩,⟨Z2026,(R Z6670 u64 64),Z2026,Z2026⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z346 4),Z4288,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),Z5562,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u111 111),(R Z7447 u30 30),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R u68 Z580 68),Z4644,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1461,Z5871,Z1461,Z1461⟩,⟨Z2507,(R (R Z7793 u46 46) u64 64),Z2507,Z2507⟩,Z3445⟩,⟨⟨Z888,(R (R Z4970 u15 15) u79 79),Z888,Z888⟩,⟨(R (R Z1763 u102 102) u106 106),Z6330,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u53 Z2757 53),Z3713⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4088 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1158 87),(R Z5359 u102 102),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2061,(R (R Z6880 u46 46) u64 64),Z2061,Z2061⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z387,Z4346,Z387,Z387⟩,⟨Z1335,(R Z5686 u102 102),Z1335,Z1335⟩,⟨(R Z2290 u106 106),(R Z7522 u30 30),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u78 Z633 78),Z4694,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1533,Z6030,Z1533,Z1533⟩,(R Z2634 u52 52),Z3506⟩,⟨⟨(R u87 Z944 87),(R (R (R Z5001 u15 15) u79 79) u102 102),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u4 Z1827 4),Z6418,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2809 53),Z3762⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4114 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1181 87),Z5402,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z7026 u64 64),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u42 Z450 42),Z4420,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1370,Z5732,Z1370,Z1370⟩,⟨(R u47 Z2403 47),(R Z7659 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3337⟩,⟨⟨(R u78 Z691 78),(R (R Z4913 u15 15) u79 79),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u87 Z1594 87),Z6150,(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u124 (R u116 Z2710 116) 124),Z3591⟩,⟨⟨(R u68 Z1004 68),(R (R Z5029 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),Z6498,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2883 u64 64),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z5056 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,Z6602,Z1984,Z1984⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z277 u102 102),Z4182,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u57 Z1248 57),Z5488,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R (R Z7361 u30 30) u64 64),Z2198,Z2198⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z548 4),Z4596,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1399 32),Z5831,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2495,(R (R Z7737 u30 30) u46 46),Z2495,Z2495⟩,Z3413⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z4954 u15 15) u79 79) u102 102),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1706,(R Z6278 u46 46),Z1706,Z1706⟩,(R u117 Z2744 117),Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4065 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1117,Z5177,Z1117,Z1117⟩,⟨Z2030,(R Z6688 u64 64),Z2030,Z2030⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z353 4),Z4296,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1310 u30 30),Z5571,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2240 u111 111),(R Z7460 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3205⟩,⟨⟨(R u68 Z587 68),Z4666,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1471 u30 30),Z5970,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7822 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3470⟩,⟨⟨Z899,(R (R Z4974 u15 15) u79 79),Z899,Z899⟩,⟨Z1787,Z6350,Z1787,Z1787⟩,(R u53 Z2761 53),Z3727⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4092 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1163 87),Z5372,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2073,(R Z6942 u46 46),Z2073,Z2073⟩,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z404 1),Z4362,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1339,(R Z5691 u102 102),Z1339,Z1339⟩,⟨Z2330,(R Z7542 u46 46),Z2330,Z2330⟩,Z3292⟩,⟨⟨(R u78 Z679 78),Z4708,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1543 78),Z6070,(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2659,Z3531⟩,⟨⟨Z958,(R (R Z5006 u15 15) u79 79),Z958,Z958⟩,⟨(R u68 Z1848 68),(R Z6448 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2834 117),Z3778⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4118 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1197 32),Z5417,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2125 121),Z7083,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z478 78),(R Z4482 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1375,Z5746,Z1375,Z1375⟩,⟨(R u47 Z2409 47),(R Z7677 u64 64),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3352⟩,⟨⟨(R u78 Z695 78),(R (R Z4917 u15 15) u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1612 32),Z6174,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2724 53),Z3596⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R (R Z5034 u15 15) u79 79),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u53 Z1891 53),(R Z6518 u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2895,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27345 ok27345)
