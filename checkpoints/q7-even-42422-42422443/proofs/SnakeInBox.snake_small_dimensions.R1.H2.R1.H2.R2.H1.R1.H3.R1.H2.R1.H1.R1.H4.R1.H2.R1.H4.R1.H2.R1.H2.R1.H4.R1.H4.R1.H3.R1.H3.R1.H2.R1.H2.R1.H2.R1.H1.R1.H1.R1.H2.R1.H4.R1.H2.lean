import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s29179 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 112159112134702) (lf 548869) (lf 548869)) (node (lf 11879653541) (lf 7896026217641687826484) (lf 11879653541) (lf 11879653541)) (node (lf 6107619411) (lf 8265123247394833252438) (lf 6107619411) (lf 6107619411)) (node (lf 9445818463007429755056) (lf 140747018305550) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1812045835) (lf 1026922978548154426) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 9298239976024551850036) (lf 1482805) (lf 1482805)) (node (lf 68725987057755) (lf 9298240003512342544486) (lf 68725987057755) (lf 68725987057755)) (node (lf 2089211) (lf 1153009475603660822) (lf 2089211) (lf 2089211))) (node (node (lf 14161240211) (lf 1080983766396960858) (lf 14161240211) (lf 14161240211)) (node (lf 401441) (lf 7896125300132025040954) (lf 401441) (lf 401441)) (node (lf 134705812644005) (lf 1022431475360464928) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195173) (lf 882793494069411872) (lf 3195173) (lf 3195173))) (node (node (lf 221199) (lf 1026920777309929518) (lf 221199) (lf 221199)) (node (lf 5167996939) (lf 8855401037858544992332) (lf 5167996939) (lf 5167996939)) (node (lf 2056431) (lf 7674512144379207122956) (lf 2056431) (lf 2056431)) (node (lf 3440987) (lf 114355383959612) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597575) (lf 8926461998) (lf 1597575) (lf 1597575)) (node (lf 11476967565) (lf 8855274923874838855732) (lf 11476967565) (lf 11476967565)) (node (lf 12544308438262711091220) (lf 9298194958719975735382) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2023635) (lf 140747018567694) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 981896877879017548) (lf 1155211) (lf 1155211)) (node (lf 100617327796375) (lf 8043699250522946633782) (lf 100617327796375) (lf 100617327796375)) (node (lf 794703) (lf 124803965747212) (lf 794703) (lf 794703)) (node (lf 141304358953151) (lf 1153030366324899862) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 963870386017198214) (lf 1135030260460388448) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 6778593349) (lf 1135009369000886330) (lf 6778593349) (lf 6778593349)) (node (lf 9076870068535266394310) (lf 138000520937520) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522863) (lf 140748494700580) (lf 3522863) (lf 3522863))) (node (node (lf 3422904355) (lf 963882476215304238) (lf 3422904355) (lf 3422904355)) (node (lf 51132458639373) (lf 9371954907919625748556) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177957) (lf 8560262104693537964044) (lf 16175177957) (lf 16175177957)) (node (lf 3424615) (lf 127556100358236) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1613957) (lf 1080962875676033076) (lf 1613957) (lf 1613957)) (node (lf 25841409253391) (lf 1026919677798498356) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076770979996205891734) (lf 9298185953719744233562) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958517) (lf 855780696156143636) (lf 958517) (lf 958517))) (node (node (lf 2214731789) (lf 119855827861582) (lf 2214731789) (lf 2214731789)) (node (lf 8120606745) (lf 8043744286519220420662) (lf 8120606745) (lf 8120606745)) (node (lf 6510321697) (lf 140754333843470) (lf 6510321697) (lf 6510321697)) (node (lf 141304157569248) (lf 140747823611930) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14563877013) (lf 1144040757645852677) (lf 14563877013) (lf 14563877013)) (node (lf 127008023060679) (lf 8412724206189379584058) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 17181925436) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 936845484885508144) (lf 3547567) (lf 3547567))) (node (node (lf 15369281699) (lf 139646433083438) (lf 15369281699) (lf 15369281699)) (node (lf 5436465167) (lf 1008923970718318670) (lf 5436465167) (lf 5436465167)) (node (lf 7449927759) (lf 7969669057857863204878) (lf 7449927759) (lf 7449927759)) (node (lf 3359091) (lf 8560262136579375169606) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1253511) (lf 100064618807350) (lf 1253511) (lf 1253511)) (node (lf 131953274978448) (lf 9298140896832749518900) (lf 131953274978448) (lf 131953274978448)) (node (lf 123159866687640) (lf 9371972933313251541088) (lf 123159866687640) (lf 123159866687640)) (node (lf 17114783975) (lf 1153035863748902932) (lf 17114783975) (lf 17114783975))) (node (node (lf 7674638256168252850316) (lf 1026938369496236039) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126002723126591642) (lf 1008906380142968886) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140752589553824) (lf 124804636835862) (lf 140752589553824) (lf 140752589553824)) (node (lf 3326221) (lf 7674638256163890004000) (lf 3326221) (lf 3326221))) (node (node (lf 10403094669) (lf 819754091852234798) (lf 10403094669) (lf 10403094669)) (node (lf 7047094345) (lf 9372026955618059157562) (lf 7047094345) (lf 7047094345)) (node (lf 1007725) (lf 118753900331096) (lf 1007725) (lf 1007725)) (node (lf 3457359) (lf 1153040263674527792) (lf 3457359) (lf 3457359))) (node (node (lf 1035920284480454790) (lf 1035953265466703918) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 101553901350691461164236816) (lf 1144037459110920270) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488242360368) (lf 720654011879129102) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3441021)))) (node (node (node (node (lf 548875) (lf 117656670355502) (lf 548875) (lf 548875)) (node (lf 3154468899) (lf 8486322028001467220020) (lf 3154468899) (lf 3154468899)) (node (lf 14698569923) (lf 981902374564741206) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 1044939576684904462) (lf 974947) (lf 974947))) (node (node (lf 10403029131) (lf 102263507845178) (lf 10403029131) (lf 10403029131)) (node (lf 3557072917) (lf 9372080995515052818484) (lf 3557072917) (lf 3557072917)) (node (lf 6510321741) (lf 9372081023002843512934) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347548) (lf 1153018271696814102) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10182836929063844724740) (lf 119855828107354) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 97322144410151951708749891) (lf 8486421110491804434490) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074085041039229092) (lf 140752723378208) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326245) (lf 936836689597956128) (lf 3326245) (lf 3326245))) (node (node (lf 270361) (lf 918836583665713198) (lf 270361) (lf 270361)) (node (lf 13758980291) (lf 8265123241897275113548) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 7674593209172499939340) (lf 1859755) (lf 1859755)) (node (lf 3277151) (lf 140751984590908) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335443) (lf 139647037456430) (lf 1335443) (lf 1335443)) (node (lf 15906152589) (lf 918833285265195060) (lf 15906152589) (lf 15906152589)) (node (lf 48934106488855) (lf 1135024762164019286) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 6493974571253223391252) (lf 1859763) (lf 1859763))) (node (node (lf 3154255887) (lf 1026932874287022156) (lf 3154255887) (lf 3154255887)) (node (lf 135801968320663) (lf 8855355989767643299894) (lf 135801968320663) (lf 135801968320663)) (node (lf 745559) (lf 1022407284896333838) (lf 745559) (lf 745559)) (node (lf 9445881521099734106302) (lf 1153040261929697302) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2214797335) (lf 1080989263955099748) (lf 2214797335) (lf 2214797335)) (node (lf 125907840311491) (lf 8486466146488078221370) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 124806381666352) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309875) (lf 792724797909237798) (lf 3309875) (lf 3309875))) (node (node (lf 12013838499) (lf 1080976068271767598) (lf 12013838499) (lf 12013838499)) (node (lf 100344827939107644646129676) (lf 9298185946023162839116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484325) (lf 1153049057351761932) (lf 16980484325) (lf 16980484325)) (node (lf 3391851) (lf 8560181070686570725444) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 1135006071204577332) (lf 319495) (lf 319495)) (node (lf 11142328842871013457934) (lf 1135006070466002996) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 6510288983) (lf 9298194960918998990938) (lf 6510288983) (lf 6510288983)) (node (lf 138554908639412) (lf 936830091722719252) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 5436088337) (lf 131950321729614) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 8855401025763917086774) (lf 1531963) (lf 1531963)) (node (lf 53332555800657) (lf 1022408384810631188) (lf 53332555800657) (lf 53332555800657)) (node (lf 3547567) (lf 140747823874074) (lf 3547567) (lf 3547567))) (node (node (lf 3959644171) (lf 131950321795184) (lf 3959644171) (lf 3959644171)) (node (lf 8486466154191170060422) (lf 9298167921729048674362) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1022435875822960708) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293509) (lf 140749300006960) (lf 3293509) (lf 3293509))) (node (node (lf 125906229469349) (lf 117655797940270) (lf 125906229469349) (lf 125906229469349)) (node (lf 1712209) (lf 1135024762163740750) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 5903651735997144842254) (lf 7449731119) (lf 7449731119)) (node (lf 3539315) (lf 8560262142076933308496) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1253509) (lf 918836587491065914) (lf 1253509) (lf 1253509)) (node (lf 3959840803) (lf 1008905280631341108) (lf 3959840803) (lf 3959840803)) (node (lf 1794139) (lf 9298240000213807661152) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 5903651740395191353366) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 1080981567373705302) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860085) (lf 8855464076158700388406) (lf 68723570860085) (lf 68723570860085)) (node (lf 811075) (lf 1022413882771505178) (lf 811075) (lf 811075)) (node (lf 3227925) (lf 104464342548512) (lf 3227925) (lf 3227925))) (node (node (lf 10738679956) (lf 1008905279020367918) (lf 10738679956) (lf 10738679956)) (node (lf 14564270279) (lf 963882476215320652) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 127558583386204) (lf 909387) (lf 909387)) (node (lf 3342673) (lf 114361960628284) (lf 3342673) (lf 3342673))) (node (node (lf 1384489) (lf 1144039658134208558) (lf 1384489) (lf 1384489)) (node (lf 123709085556881) (lf 1135032458745249870) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 1153011674090078222) (lf 132507191877809) (lf 132507191877809)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855827861550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520702000933650442) (lf 9371765743541136310324) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6241853509) (lf 8486511197877514797142) (lf 6241853509) (lf 6241853509)) (node (lf 679987) (lf 891790797719519246) (lf 679987) (lf 679987))) (node (node (lf 13624270987) (lf 1144016568389681157) (lf 13624270987) (lf 13624270987)) (node (lf 134152566751396) (lf 8264979114614571089974) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510305367) (lf 1144052852273938552) (lf 6510305367) (lf 6510305367)) (node (lf 14020088509751603462204) (lf 1044917583901851670) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1237015) (lf 1026943867054456839) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 9371864826031473524794) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 124805710315558) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 1153040262600785952) (lf 3309863) (lf 3309863))) (node (node (lf 15100813457) (lf 1008908577555300398) (lf 15100813457) (lf 15100813457)) (node (lf 14698504331) (lf 981896877006602316) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 140750240186380) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3514795) (lf 972885284402954308) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 918833288956182580) (lf 1089541) (lf 1089541)) (node (lf 129754184630412) (lf 8486421107193269551156) (lf 129754184630412) (lf 129754184630412)) (node (lf 135804250415303) (lf 8486511200076538052698) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389599349) (lf 7969714097152671875092) (lf 8389599349) (lf 8389599349))) (node (node (lf 79174434898054) (lf 112159112495180) (lf 79174434898054) (lf 79174434898054)) (node (lf 1107986125593821334) (lf 963870381587415094) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523538511) (lf 1022425976594284558) (lf 8523538511) (lf 8523538511)) (node (lf 141304359002353) (lf 7969714100451206758426) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 204821) (lf 1135032459349426276) (lf 204821) (lf 204821)) (node (lf 1026932878448541828) (lf 9371909862027747311674) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642343) (lf 12751495228) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440955) (lf 140748628918310) (lf 3440955) (lf 3440955))) (node (node (lf 10773132748219717271556) (lf 117653516173358) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 936861435992506508) (lf 9371981929517390020684) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2072813) (lf 7674512145478718750734) (lf 2072813) (lf 2072813)) (node (lf 3285391) (lf 1153040265016705092) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 918834388467810358) (lf 1368199) (lf 1368199)) (node (lf 3288719377) (lf 963869284357554228) (lf 3288719377) (lf 3288719377)) (node (lf 8120967257) (lf 9372026973210245202010) (lf 8120967257) (lf 8120967257)) (node (lf 8121147479) (lf 140747420958740) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456911) (lf 8053702663) (lf 11879456911) (lf 11879456911)) (node (lf 11585104750433446281242) (lf 8412697182392592056374) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12986944727638820388896) (lf 1022435872601735188) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227913) (lf 738678305993293856) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 1144046255673950320) (lf 14698111123) (lf 14698111123)) (node (lf 4899528773) (lf 1026922977675739194) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110461640) (lf 1022431477910601798) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260743) (lf 7969876242132420296752) (lf 3260743) (lf 3260743))) (node (node (lf 56628540203047) (lf 1035947767908483118) (lf 56628540203047) (lf 56628540203047)) (node (lf 62127843434513) (lf 1035947767908483150) (lf 62127843434513) (lf 62127843434513)) (node (lf 139654084813030) (lf 1153006176531857422) (lf 139654084813030) (lf 139654084813030)) (node (lf 3424633) (lf 140751984623704) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1384593) (lf 102263641718842) (lf 1384593) (lf 1384593)) (node (lf 12550840499) (lf 8855464075059188760628) (lf 12550840499) (lf 12550840499)) (node (lf 120410684874907) (lf 1035953266674679908) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147481) (lf 1153006177068728342) (lf 8121147481) (lf 8121147481))) (node (node (lf 10134659219) (lf 1008926169741606917) (lf 10134659219) (lf 10134659219)) (node (lf 12819316918) (lf 1035927977907241014) (lf 12819316918) (lf 12819316918)) (node (lf 1859779) (lf 124804905271322) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 1044923081459990560) (lf 3211543) (lf 3211543))) (node (node (lf 2214813719) (lf 98964099989550) (lf 2214813719) (lf 2214813719)) (node (lf 15638012101) (lf 1035940071326990412) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 5460875833932270125068) (lf 614443) (lf 614443)) (node (lf 3473749) (lf 936856480001851452) (lf 3473749) (lf 3473749))) (node (node (lf 7046766631) (lf 131949449314350) (lf 7046766631) (lf 7046766631)) (node (lf 1008921229187940496) (lf 1135033558256894030) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303419314353) (lf 792711603769704462) (lf 141303419314353) (lf 141303419314353)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 126452763508782) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 8043618184630142189620) (lf 12550758563) (lf 12550758563)) (node (lf 12544308438262711205956) (lf 9371954913417183887446) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2007267) (lf 936826793993306126) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 112159246368844) (lf 1155085) (lf 1155085)) (node (lf 134152566636692) (lf 9297996782744185028662) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510272591) (lf 1022413881831981068) (lf 6510272591) (lf 6510272591)) (node (lf 140754468946156) (lf 104463671722006) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 118209782161559) (lf 1080987064931844192) (lf 118209782161559) (lf 118209782161559)) (node (lf 1613893) (lf 1026922976333381690) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 124805710577702) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408175) (lf 792723698397610020) (lf 3408175) (lf 3408175))) (node (node (lf 2885984291) (lf 102262634922030) (lf 2885984291) (lf 2885984291)) (node (lf 51132727140427) (lf 8486511192379956658252) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584194637) (lf 7969930265536739541004) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 114361960726608) (lf 3457381) (lf 3457381)))) (node (node (node (lf 565253) (lf 1008905281503756340) (lf 565253) (lf 565253)) (node (lf 26941189349391) (lf 9371864822732938641460) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804116066455) (lf 9371954915616207143002) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566565) (lf 7305649324896429572116) (lf 8389566565) (lf 8389566565))) (node (node (lf 1140973581) (lf 1144026464598868044) (lf 1140973581) (lf 1140973581)) (node (lf 450601) (lf 1080963973643878454) (lf 450601) (lf 450601)) (node (lf 12913288357932333449294) (lf 1044959917650018318) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 141304291885296) (lf 855780696558796826) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10268893333) (lf 1080990363466727526) (lf 10268893333) (lf 10268893333)) (node (lf 56630687948871) (lf 8855419042361449857082) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227497) (lf 124809065988156) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244349) (lf 1153049059096592422) (lf 3244349) (lf 3244349))) (node (node (lf 11342749859) (lf 126450682937390) (lf 11342749859) (lf 11342749859)) (node (lf 1062963875027648652) (lf 1135019264605880396) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523751535) (lf 6493929531958414721038) (lf 8523751535) (lf 8523751535)) (node (lf 3457393) (lf 936857580318883910) (lf 3457393) (lf 3457393)))) (node (node (node (lf 598033) (lf 1026920779524898870) (lf 598033) (lf 598033)) (node (lf 7583703057) (lf 8412697181293080428596) (lf 7583703057) (lf 7583703057)) (node (lf 123709622509769) (lf 8486529217773582450784) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800631) (lf 140750240251924) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940557) (lf 139647037456462) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276699) (lf 9298140897932261146678) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345375905) (lf 124804636573718) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178765) (lf 1153012774809681952) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 139646903238776) (lf 120409073868947) (lf 120409073868947)) (node (lf 5436416069) (lf 9298194943326812946490) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110232232) (lf 1022435876628267088) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3440973) (lf 7969930285327948841008) (lf 3440973) (lf 3440973))) (node (node (lf 100616656707747) (lf 1144034160575987758) (lf 100616656707747) (lf 100616656707747)) (node (lf 62128917192721) (lf 1144034160575987790) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 7231844330904412749838) (lf 62129454063665) (lf 62129454063665)) (lf 3219847))) (node (node (node (lf 1646761) (lf 981886982408585274) (lf 1646761) (lf 1646761)) (node (lf 12282388643) (lf 8855473082258443518004) (lf 12282388643) (lf 12282388643)) (node (lf 1126020317460381850) (lf 9372026978707803340900) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1040507) (lf 7231844335302459260950) (lf 1040507) (lf 1040507))) (node (node (lf 10403111059) (lf 1026940570734198874) (lf 10403111059) (lf 10403111059)) (node (lf 17047216310) (lf 1135007169977974838) (lf 17047216310) (lf 17047216310)) (node (lf 107598678076773038304280644) (lf 124805307662368) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359007) (lf 972881983854805024) (lf 3359007) (lf 3359007))) (node (node (lf 270359) (lf 918834384642424878) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 8043744298613848326220) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 7969633027961332547596) (lf 2056429) (lf 2056429)) (node (lf 3277145) (lf 972886377069330492) (lf 3277145) (lf 3277145))) (node (node (lf 860201) (lf 1144052852273938478) (lf 860201) (lf 860201)) (node (lf 8855446076609772716176) (lf 1144046255204073550) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464107210014896) (lf 1153018271159943182) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 98964972404782))))) (node (node (node (node (node (lf 155655) (lf 112159246352430) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 8043600170231632674868) (lf 15637749925) (lf 15637749925)) (node (lf 14698602707) (lf 8412697199984778100822) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 882809990099271694) (lf 974965) (lf 974965))) (node (node (lf 2885787659) (lf 1026922978682372154) (lf 2885787659) (lf 2885787659)) (node (lf 3557187605) (lf 9372026952319524274228) (lf 3557187605) (lf 3557187605)) (node (lf 6241869901) (lf 9372026979807314968678) (lf 6241869901) (lf 6241869901)) (node (lf 2056411) (lf 1153012774138593302) (lf 2056411) (lf 2056411))) (node (node (lf 7748434236364146507923) (lf 119854821228549) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175925887369248) (lf 8043699252721969889338) (lf 175925887369248) (lf 175925887369248)) (node (lf 128108474179749) (lf 1022435873407041568) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227941) (lf 8560172043696106668064) (lf 3227941) (lf 3227941))) (node (node (lf 188431) (lf 1035927976698888238) (lf 188431) (lf 188431)) (node (lf 6107553867) (lf 963882478497087564) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 7969660049559096819724) (lf 1958091) (lf 1958091)) (node (lf 3473755) (lf 1044949469739221052) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 9060679726) (lf 1204363) (lf 1204363)) (node (lf 11879620749) (lf 837768494790950964) (lf 11879620749) (lf 11879620749)) (node (lf 1761367) (lf 1080981566367072342) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 1153049057485979662) (lf 2023603) (lf 2023603))) (node (node (lf 13758472331) (lf 981896878013235276) (lf 13758472331) (lf 13758472331)) (node (lf 105015642742935) (lf 8265060179407863906358) (lf 105015642742935) (lf 105015642742935)) (node (lf 1040481) (lf 1022398488803180558) (lf 1040481) (lf 1040481)) (node (lf 141304358887615) (lf 1153035863883120662) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 963870385950048390) (lf 1144037459580928096) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 6778626117) (lf 1144016568389845050) (lf 6778626117) (lf 6778626117)) (node (lf 9076870068535266394278) (lf 1022424879364341808) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309873) (lf 7305793448880598712356) (lf 3309873) (lf 3309873))) (node (node (lf 87650737709102135901454371) (lf 981896874993221678) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 100344827939109294114947140) (lf 8486529206778466173004) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980517101) (lf 1153040261258608652) (lf 16980517101) (lf 16980517101)) (node (lf 3457383) (lf 17181425756) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1105927) (lf 98964972961844) (lf 1105927) (lf 1105927)) (node (lf 11142049619144025096206) (lf 1035926877187457076) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1108004270018969750) (lf 9371972930014716657754) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980549861) (lf 792714904452071444) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288473613) (lf 123151745400837) (lf 3288473613) (lf 3288473613)) (node (lf 991273) (lf 8265105215404137693238) (lf 991273) (lf 991273)) (node (lf 6510288977) (lf 1022399588717477908) (lf 6510288977) (lf 6510288977)) (node (lf 3162371) (lf 104463940157466) (lf 3162371) (lf 3162371))) (node (node (lf 14563942553) (lf 1144040758115811430) (lf 14563942553) (lf 14563942553)) (node (lf 127008023044291) (lf 8486511182484352008250) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751456828358694338600) (lf 124807724646468) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359043) (lf 972874282441343024) (lf 3359043) (lf 3359043))) (node (node (lf 125906229436579) (lf 981902372551442478) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302214671) (lf 1035945568885194830) (lf 5302214671) (lf 5302214671)) (node (lf 7449927727) (lf 675618015605342222) (lf 7449927727) (lf 7449927727)) (node (lf 3391859) (lf 1153040265150922822) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1384583) (lf 1135007170716205110) (lf 1384583) (lf 1384583)) (node (lf 1466419) (lf 9371927873127721943092) (lf 1466419) (lf 1466419)) (node (lf 119311374549144) (lf 8855473106447699329120) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783959) (lf 1153040261795479572) (lf 17114783959) (lf 17114783959))) (node (node (lf 1204243) (lf 1026938371845161046) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 9298167919530025418806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214162190496) (lf 1044959918186889238) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162383) (lf 7969786161343779700768) (lf 3162383) (lf 3162383))) (node (node (lf 10805747853) (lf 837768490630152238) (lf 10805747853) (lf 10805747853)) (node (lf 7047159881) (lf 1135009369001230394) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 124809066020952) (lf 893003) (lf 893003)) (node (lf 3178833) (lf 140749300269104) (lf 3178833) (lf 3178833))) (node (node (lf 8486322021408760414342) (lf 1080989262411497518) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 123709085556937) (lf 1035953265466703950) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312604388730732592) (lf 8560009904213916385294) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3473789)))) (node (node (node (node (lf 286739) (lf 119852807602181) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 8855256909476329340980) (lf 3959808043) (lf 3959808043)) (node (lf 14698569875) (lf 9298140915524447191126) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 140750240202766) (lf 974931) (lf 974931))) (node (node (lf 13624254603) (lf 102263642062906) (lf 13624254603) (lf 13624254603)) (node (lf 33538661720085) (lf 7527109351664846848054) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389402717) (lf 1135039055815180400) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347516) (lf 104463671459862) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12147925139) (lf 1135026961925505114) (lf 12147925139) (lf 12147925139)) (node (lf 13356277955) (lf 8855355991966666555450) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 124805576097828) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162407) (lf 1153035864554209312) (lf 3162407) (lf 3162407))) (node (node (lf 794657) (lf 102259816349742) (lf 794657) (lf 794657)) (node (lf 14698520779) (lf 8412697194487219961932) (lf 14698520779) (lf 14698520779)) (node (lf 2056395) (lf 792710504258076684) (lf 2056395) (lf 2056395)) (node (lf 3318163) (lf 127550328897596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 819754097153851444) (lf 1597587) (lf 1597587)) (node (lf 96768433094796) (lf 7896125296833490157620) (lf 96768433094796) (lf 96768433094796)) (node (lf 5839052823) (lf 1144031961552978006) (lf 5839052823) (lf 5839052823)) (node (lf 1728691) (lf 720657308266528788) (lf 1728691) (lf 1728691))) (node (node (lf 5301985295) (lf 1035940073541779532) (lf 5301985295) (lf 5301985295)) (node (lf 855784546461073558) (lf 918834387595395126) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523571279) (lf 1022408384407977998) (lf 8523571279) (lf 8523571279)) (node (lf 1153061709118619838) (lf 140747555438614) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 204823) (lf 125353252028516) (lf 204823) (lf 204823)) (node (lf 918844288368394372) (lf 8855401027962940342330) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 96765278388272) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 792724800056721446) (lf 3277113) (lf 3277113))) (node (node (lf 12013854883) (lf 112158239719470) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 9371972922318135263308) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 5534689832924518449166) (lf 15906676941) (lf 15906676941)) (node (lf 3441003) (lf 936856480807256132) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 1144013270325116980) (lf 581639) (lf 581639)) (node (lf 11142328842871013425166) (lf 1144013269854961716) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8120901719) (lf 9371981937213971415130) (lf 8120901719) (lf 8120901719)) (node (lf 2023543) (lf 972858889278554132) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 131950455947342) (lf 5436219409) (lf 5436219409)) (node (lf 33539064487963) (lf 963870383869182006) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555800609) (lf 124804502355988) (lf 53332555800609) (lf 53332555800609)) (node (lf 3383707) (lf 1153049058291286042) (lf 3383707) (lf 3383707))) (node (node (lf 6107127819) (lf 131950456012912) (lf 6107127819) (lf 6107127819)) (node (lf 1035945575462789254) (lf 9371954898024021098554) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404841) (lf 124807723843652) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342661) (lf 972881984928546864) (lf 3342661) (lf 3342661))) (node (node (lf 15369412773) (lf 1135024762163740718) (lf 15369412773) (lf 15369412773)) (node (lf 53331750412365) (lf 1144031961552699470) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 855768601125404686) (lf 16175194343) (lf 16175194343)) (node (lf 3252619) (lf 1153040265822011472) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1384581) (lf 918836587625283642) (lf 1384581) (lf 1384581)) (node (lf 3959840787) (lf 9298167918430513791028) (lf 3959840787) (lf 3959840787)) (node (lf 6241869851) (lf 1135030259722158176) (lf 6241869851) (lf 6241869851)) (node (lf 16577650871) (lf 855768601662275606) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 117656804851798) (lf 1812127763) (lf 1812127763)) (node (lf 8389107765) (lf 1026920778652483638) (lf 8389107765) (lf 8389107765)) (node (lf 811043) (lf 1022424877887946778) (lf 811043) (lf 811043)) (node (lf 3277077) (lf 936836688792485920) (lf 3277077) (lf 3277077))) (node (node (lf 10738679948) (lf 1026919677798285358) (lf 10738679948) (lf 10738679948)) (node (lf 15638012103) (lf 981896874993238092) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 17180680284) (lf 909355) (lf 909355)) (node (lf 3375445) (lf 118760007204924) (lf 3375445) (lf 3375445))) (node (node (lf 2751782949) (lf 1080990361923141678) (lf 2751782949) (lf 2751782949)) (node (lf 132506252353737) (lf 1144039658134208590) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 7305658328797149446158) (lf 141303419347153) (lf 141303419347153)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 123154362794030) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 7527109350565335220276) (lf 1400995) (lf 1400995)) (node (lf 6241853461) (lf 8855446079352376918102) (lf 6241853461) (lf 6241853461)) (node (lf 111830139851395718072385586) (lf 8560181040999756775438) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476885643) (lf 1144016568860000314) (lf 11476885643) (lf 11476885643)) (node (lf 134152566751380) (lf 8412553067204515938358) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510305359) (lf 1022395190134030348) (lf 6510305359) (lf 6510305359)) (node (lf 1153060609606975724) (lf 140747555176470) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838675991) (lf 1026943869403299936) (lf 5838675991) (lf 5838675991)) (node (lf 14161600707) (lf 963872580610670650) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 124807321796646) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326247) (lf 1044923081460252704) (lf 3326247) (lf 3326247))) (node (node (lf 123156108083344) (lf 1026922976333217838) (lf 123156108083344) (lf 123156108083344)) (node (lf 981896882577490058) (lf 9298140910026889052236) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941613) (lf 1153029266142167052) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 107764890959940) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106501) (lf 98964972617780) (lf 106501) (lf 106501)) (node (lf 129753781928076) (lf 8855355988668131672116) (lf 129753781928076) (lf 129753781928076)) (node (lf 119311441649815) (lf 8855446081551400173658) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 720657310414012436) (lf 8121131109) (lf 8121131109))) (node (node (lf 9664848006) (lf 112159246712908) (lf 9664848006) (lf 9664848006)) (node (lf 1107989974220062870) (lf 981884780365332534) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 712783) (lf 1022431474152505358) (lf 712783) (lf 712783)) (node (lf 141304359002337) (lf 720660608948895770) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 5972893717) (lf 1135032459483644004) (lf 5972893717) (lf 5972893717)) (node (lf 1026932878649892996) (lf 8265123232001670463546) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243913) (lf 15235268668) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473723) (lf 140750240399398) (lf 3473723) (lf 3473723))) (node (node (lf 10773348921001831055364) (lf 119852807864366) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707800064226900869260) (lf 1080976068808933452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941709) (lf 1153002877996924942) (lf 1941709) (lf 1941709)) (node (lf 3375473) (lf 140750642446404) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1630343) (lf 918834388602028086) (lf 1630343) (lf 1630343)) (node (lf 7583703087) (lf 9298122882434240004148) (lf 7583703087) (lf 7583703087)) (node (lf 8120901705) (lf 1135026961187274842) (lf 8120901705) (lf 8120901705)) (node (lf 8121147447) (lf 882809990501924884) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940559) (lf 9060679758) (lf 14026940559) (lf 14026940559)) (node (lf 11585104750433446215706) (lf 8486484158687564480566) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 141302345441489) (lf 124804502618132) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260681) (lf 8560027928508030550048) (lf 3260681) (lf 3260681))) (node (node (lf 12550627467) (lf 1144046255808168048) (lf 12550627467) (lf 12550627467)) (node (lf 5436416071) (lf 9298185936127558189114) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110461608) (lf 1022435875957178438) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293511) (lf 882802290162434096) (lf 3293511) (lf 3293511))) (node (node (lf 88858040197222780681601030) (lf 1080983764853276718) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62127843418185) (lf 1080983764853276750) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 6493974567954688507918) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 1153049062452035672) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646737) (lf 963872583764852794) (lf 1646737) (lf 1646737)) (node (lf 12148170915) (lf 1026919679140855860) (lf 12148170915) (lf 12148170915)) (node (lf 137453652033738) (lf 9298194966416557129828) (lf 137453652033738) (lf 137453652033738)) (node (lf 8121032793) (lf 6493974572352735019030) (lf 8121032793) (lf 8121032793))) (node (node (lf 10403094675) (lf 1008926172224684122) (lf 10403094675) (lf 10403094675)) (node (lf 139650796044470) (lf 9298194941127789690934) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859747) (lf 1022407286104293408) (lf 1859747) (lf 1859747)) (node (lf 3227927) (lf 140748226265120) (lf 3227927) (lf 3227927))) (node (node (lf 2214813711) (lf 1135006070465789998) (lf 2214813711) (lf 2214813711)) (node (lf 14564335817) (lf 112158239735884) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 6124958620587021942796) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490133) (lf 972885277557686332) (lf 3490133) (lf 3490133))) (node (node (lf 3288670245) (lf 1135039055815114798) (lf 3288670245) (lf 3288670245)) (node (lf 1080978823225868432) (lf 1144040757645852750) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132506789224625) (lf 855780695753490446) (lf 132506789224625) (lf 132506789224625)) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 126452897726510) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 8264979113515059462196) (lf 12550758539) (lf 12550758539)) (node (lf 12544308438262711205908) (lf 8486529212276024311894) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2007251) (lf 8560226076996030562318) (lf 2007251) (lf 2007251))) (node (node (lf 1206973497100812292) (lf 963882476215304197) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1499191) (lf 9371783759039157452854) (lf 1499191) (lf 1499191)) (node (lf 8523620439) (lf 1022424876948422668) (lf 8523620439) (lf 8523620439)) (node (lf 139105000128748) (lf 1044939577221775382) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 118209782145171) (lf 123154228772960) (lf 118209782145171) (lf 118209782145171)) (node (lf 4899512387) (lf 1035930175722340410) (lf 4899512387) (lf 4899512387)) (node (lf 135805324288167) (lf 140748629237798) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440943) (lf 1153018272636338212) (lf 3440943) (lf 3440943))) (node (node (lf 3422855203) (lf 1135009369000722478) (lf 3422855203) (lf 3422855203)) (node (lf 51132727140421) (lf 8855446073854818779212) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501029) (lf 936825694481678348) (lf 8389501029) (lf 8389501029)) (node (lf 3506533) (lf 140751448555600) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1155205) (lf 1008905281637974068) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 963869282075787316) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108004270019068102) (lf 8486529214475047567450) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1024117) (lf 7674584206371291693076) (lf 1024117) (lf 1024117))) (node (node (lf 2214731791) (lf 117656804573262) (lf 2214731791) (lf 2214731791)) (node (lf 450585) (lf 100063611830326) (lf 450585) (lf 450585)) (node (lf 1843297) (lf 140747018625038) (lf 1843297) (lf 1843297)) (node (lf 141304291885280) (lf 1153018271965249562) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10805780631) (lf 126452763656294) (lf 10805780631) (lf 10805780631)) (node (lf 98530627489893313900199942) (lf 981886981401952314) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 15234465852) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 104465416290352) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063587) (lf 131948912164910) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535523139655) (lf 1144026463994839116) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 675618013457858574) (lf 7584211023) (lf 7584211023)) (node (lf 3482023) (lf 8560226107782356140102) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760605869320014184452) (lf 1080963975053443126) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 8486484157588052852788) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709622509721) (lf 8855464099248444571744) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798679) (lf 1153029266679037972) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 981902375571374166) (lf 11879587985) (lf 11879587985)) (node (lf 1126004372998078634) (lf 8412724203990356328502) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140752589619408) (lf 1022424877619511318) (lf 140752589619408) (lf 140752589619408)) (node (lf 3195149) (lf 792721499374354464) (lf 3195149) (lf 3195149))) (node (node (lf 981886983751221386) (lf 139647037456504) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5973286981) (lf 9371981919621785370682) (lf 5973286981) (lf 5973286981)) (node (lf 1080992018976014504) (lf 124808529150032) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3457357) (lf 936845485690978352) (lf 3457357) (lf 3457357))) (node (node (lf 127005875314855) (lf 1026943867054456878) (lf 127005875314855) (lf 127005875314855)) (node (lf 101553310987325458780586000) (lf 1026943867054456910) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 7305631307199385174030) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3375485))) (node (node (node (lf 7379454317793767374980) (lf 1008908580038639674) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282388627) (lf 1035926878395613236) (lf 12282388627) (lf 12282388627)) (node (lf 1126020317460381850) (lf 1135032458745413732) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007707) (lf 7969714098252183502870) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 1026940570868416602) (lf 12013723795) (lf 12013723795)) (node (lf 499761) (lf 1144014369366933558) (lf 499761) (lf 499761)) (node (lf 107598678076773038304280612) (lf 124807321747488) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490079) (lf 104464342810656) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 100060793061422) (lf 270351) (lf 270351)) (node (lf 5302231115) (lf 8265105227498765598796) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 8559928838321111941132) (lf 1941707) (lf 1941707)) (node (lf 3342681) (lf 108857825738812) (lf 3342681) (lf 3342681))) (node (node (lf 11342766245) (lf 6863008549512073887796) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 138546787582030) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 104463134588942) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 100064484048942))))) (node (node (node (node (node (lf 155659) (lf 8926117934) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 8264961099116549947444) (lf 15637815465) (lf 15637815465)) (node (lf 14430134467) (lf 8486484176279750525014) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 936853185627815950) (lf 958547) (lf 958547))) (node (node (lf 2885804043) (lf 1080966174076698682) (lf 2885804043) (lf 2885804043)) (node (lf 4094074917) (lf 1135006070466347060) (lf 4094074917) (lf 4094074917)) (node (lf 8389369947) (lf 1135033558257041510) (lf 8389369947) (lf 8389369947)) (node (lf 2056379) (lf 792716001816215574) (lf 2056379) (lf 2056379))) (node (node (lf 1220629) (lf 119855693889626) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 8265060181606887161914) (lf 1597507) (lf 1597507)) (node (lf 134705543946405) (lf 124805307924512) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260709) (lf 7674737335355692335136) (lf 3260709) (lf 3260709))) (node (node (lf 1288047087359016974) (lf 100063611633710) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 6107521091) (lf 9298122895628379537484) (lf 6107521091) (lf 6107521091)) (node (lf 1958059) (lf 8559955859918876213260) (lf 1958059) (lf 1958059)) (node (lf 3490139) (lf 140751447654460) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 138547391594542) (lf 1335435) (lf 1335435)) (node (lf 15906250917) (lf 9297996781644673400884) (lf 15906250917) (lf 15906250917)) (node (lf 5973401671) (lf 9298239994716249522262) (lf 5973401671) (lf 5973401671)) (node (lf 2056403) (lf 5903633724897170210836) (lf 2056403) (lf 2056403))) (node (node (lf 1187981) (lf 1008918475777507404) (lf 1187981) (lf 1187981)) (node (lf 135802505322663) (lf 8412634131997808754742) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107619407) (lf 1022399588314824718) (lf 6107619407) (lf 6107619407)) (node (lf 140204310388927) (lf 972859989058846742) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1253401) (lf 1144037459715145824) (lf 1253401) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 8043744288718243676218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 1022435874480783408) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162419) (lf 891802892347424804) (lf 3162419) (lf 3162419))) (node (node (lf 11208532131) (lf 1008918473160097838) (lf 11208532131) (lf 11208532131)) (node (lf 100344827885064449117683724) (lf 8855464088253328293964) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177933) (lf 1044912086343974924) (lf 16175177933) (lf 16175177933)) (node (lf 3309929) (lf 140753059168360) (lf 3309929) (lf 3309929)))) (node (node (node (lf 122887) (lf 98964099989511) (lf 122887) (lf 122887)) (node (lf 11142328842871013457958) (lf 1080962874132250676) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1108003719927611542) (lf 8855473103149164445786) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549813) (lf 1153018271562596372) (lf 16980549813) (lf 16980549813))) (node (node (lf 5435957261) (lf 123154362794062) (lf 5435957261) (lf 5435957261)) (node (lf 991257) (lf 8412679167994082541622) (lf 991257) (lf 991257)) (node (lf 6510288929) (lf 1022405086275698708) (lf 6510288929) (lf 6510288929)) (node (lf 3416479) (lf 140750240301082) (lf 3416479) (lf 3416479))) (node (node (lf 1269787) (lf 1144040757645852679) (lf 1269787) (lf 1269787)) (node (lf 963880284776317062) (lf 8855446063959214129210) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789404901) (lf 1022425980218163268) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195205) (lf 96763197751344) (lf 3195205) (lf 3195205))) (node (node (lf 12148088997) (lf 1008923970718318638) (lf 12148088997) (lf 12148088997)) (node (lf 5302181903) (lf 1080981565829988430) (lf 5302181903) (lf 5302181903)) (node (lf 8523735119) (lf 8559964868217642598414) (lf 8523735119) (lf 8523735119)) (node (lf 3424627) (lf 140750776664134) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1646727) (lf 1144014369836744758) (lf 1646727) (lf 1646727)) (node (lf 3959857203) (lf 8412724202890844700724) (lf 3959857203) (lf 3959857203)) (node (lf 1008925627905540248) (lf 9298194964217533874272) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783927) (lf 140747421220884) (lf 17114783927) (lf 17114783927))) (node (node (lf 1543675923) (lf 1035945571099918422) (lf 1543675923) (lf 1543675923)) (node (lf 4094124085) (lf 9371954895824997842998) (lf 4094124085) (lf 4094124085)) (node (lf 827491) (lf 1022405086678351898) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 792721501521838112) (lf 3178773) (lf 3178773))) (node (node (lf 87971266199692) (lf 963869282075574318) (lf 87971266199692) (lf 87971266199692)) (node (lf 13490512069) (lf 1144016568390189114) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 1044959922616074328) (lf 892971) (lf 892971)) (node (lf 3211601) (lf 1153049059767681072) (lf 3211601) (lf 3211601))) (node (node (lf 1035927981128999046) (lf 125352379449390) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 132505178579145) (lf 1080989262411497550) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 1153009475066789902) (lf 141303419363537) (lf 141303419363537)) (lf 3506557)))) (node (node (node (node (lf 548883) (lf 119855693643822) (lf 548883) (lf 548883)) (node (lf 3154468875) (lf 819754096281436212) (lf 3154468875) (lf 3154468875)) (node (lf 981902380672499858) (lf 9371927891819419615318) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974899) (lf 1153029266276384782) (lf 974899) (lf 974899))) (node (node (lf 10403045515) (lf 1135009369605242938) (lf 10403045515) (lf 10403045515)) (node (lf 134702322458773) (lf 7896044233139708969014) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057741) (lf 1144046255204139120) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020088513050675216444) (lf 891795194289553430) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12147957909) (lf 1144034161046044762) (lf 12147957909) (lf 12147957909)) (node (lf 13624713411) (lf 918836586618650682) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 1022424878559035428) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 972865486616985632) (lf 3227943) (lf 3227943))) (node (node (lf 6509830161) (lf 963872580610506798) (lf 6509830161) (lf 6509830161)) (node (lf 13758980235) (lf 8486484170782192386124) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 1153018271025725452) (lf 2056363) (lf 2056363)) (node (lf 3473761) (lf 17180622908) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597603) (lf 837768495663366196) (lf 1597603) (lf 1597603)) (node (lf 129754184630436) (lf 8043699249423435006004) (lf 129754184630436) (lf 129754184630436)) (node (lf 103367511405016791359471638) (lf 9372081014206750490710) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9224480056518695862450) (lf 7231844334202947633172) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81605370723237347941498886) (lf 1080976069681348684) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1107989974220161190) (lf 9298077847537477845046) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 745551) (lf 1022413881966198798) (lf 745551) (lf 745551)) (node (lf 1153061709118554302) (lf 1153049058022850582) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 5972893719) (lf 125352379449351) (lf 5972893719) (lf 5972893719)) (node (lf 8412634141899923931268) (lf 963872582892437562) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 140752723509296) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359035) (lf 1153018272770555942) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 1135019264605519918) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323589) (lf 8855473095452583051340) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941733) (lf 5903624714399380570126) (lf 1941733) (lf 1941733)) (node (lf 3457387) (lf 8560226106682844512324) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1171591) (lf 1144013270459334708) (lf 1171591) (lf 1171591)) (node (lf 11142328842320922066958) (lf 8043744285419708792884) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5973401625) (lf 1080983765390327898) (lf 5973401625) (lf 5973401625)) (node (lf 8523817079) (lf 81370034962452) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731956877) (lf 8053702661) (lf 9731956877) (lf 9731956877)) (node (lf 33539064422427) (lf 9298122883533751631926) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555735073) (lf 1022424877485293588) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178761) (lf 738678303845810208) (lf 3178761) (lf 3178761))) (node (node (lf 6107389979) (lf 1135039056419192944) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575395639430) (lf 8486529196882861523002) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388489) (lf 1044959921273897028) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162439) (lf 104465416552496) (lf 3162439) (lf 3162439))) (node (node (lf 8412526037914533249156) (lf 1008926169741606958) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62127843434573) (lf 1008926169741606990) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 7969687072256372719630) (lf 17114734831) (lf 17114734831)) (node (lf 3375481) (lf 1044949469739319376) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1646725) (lf 102263507501114) (lf 1646725) (lf 1646725)) (node (lf 92484965266054652776169490) (lf 9371954894725486215220) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6107521051) (lf 1144037459111116896) (lf 6107521051) (lf 6107521051)) (node (lf 66528440295513) (lf 7969687076654419230742) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422740499) (lf 1135024762902249558) (lf 3422740499) (lf 3422740499)) (node (lf 1423205656064114740) (lf 9298185933928534933558) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1876195) (lf 1022431474957811738) (lf 1876195) (lf 1876195)) (node (lf 3293461) (lf 972865486348320800) (lf 3293461) (lf 3293461))) (node (node (lf 10335977612) (lf 1035926877187244078) (lf 10335977612) (lf 10335977612)) (node (lf 14027399365) (lf 1008918473160114252) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 17181728860) (lf 811083) (lf 811083)) (node (lf 3391829) (lf 12751437884) (lf 3391829) (lf 3391829))) (node (node (lf 3288670247) (lf 126451891093550) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353681) (lf 1080990361923141710) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 747675609643401230) (lf 132507057660081) (lf 132507057660081)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 125353251864622) (lf 1204357) (lf 1204357)) (node (lf 1532075) (lf 837768491972378676) (lf 1532075) (lf 1532075)) (node (lf 5973254165) (lf 1008923972329013334) (lf 5973254165) (lf 5973254165)) (node (lf 2023669) (lf 1153030365788028942) (lf 2023669) (lf 2023669))) (node (node (lf 13624369291) (lf 1144016568389681159) (lf 13624369291) (lf 13624369291)) (node (lf 1098977826827436180) (lf 8855274924974350483510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523620443) (lf 1022399588180606988) (lf 8523620443) (lf 8523620443)) (node (lf 1153060609606975724) (lf 882809990636142614) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838659603) (lf 1035951068658057312) (lf 5838659603) (lf 5838659603)) (node (lf 14161633475) (lf 981886979388588090) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 1022424878693253158) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162411) (lf 140748226527264) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 1035930175722176558) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 9371927886321861476428) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 7674737324360576057356) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 140750643249220) (lf 3391845) (lf 3391845)))) (node (node (node (lf 172037) (lf 963869285229969460) (lf 172037) (lf 172037)) (node (lf 129754184581260) (lf 918833288083767348) (lf 129754184581260) (lf 129754184581260)) (node (lf 135804250415255) (lf 1008926171352268890) (lf 135804250415255) (lf 135804250415255)) (node (lf 991349) (lf 8560009907512451268628) (lf 991349) (lf 991349))) (node (node (lf 9597698182) (lf 1135019265344110668) (lf 9597698182) (lf 9597698182)) (node (lf 450613) (lf 1008906378532208694) (lf 450613) (lf 450613)) (node (lf 1040471) (lf 1022435872199081998) (lf 1040471) (lf 1040471)) (node (lf 141304358904033) (lf 1153009475872096282) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 270361) (lf 1144039658604183652) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 8412697184591615311930) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 12751691836) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506491) (lf 1153030367398641702) (lf 3506491) (lf 3506491))) (node (node (lf 88255274414891845003001860) (lf 123151745400878) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1062963875027697804) (lf 9298239989218691383372) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1957999) (lf 5682272792713718054926) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 1153049061109858372) (lf 3408241) (lf 3408241)))) (node (node (node (lf 204817) (lf 981884783251111990) (lf 204817) (lf 204817)) (node (lf 62125695688721) (lf 9371909858729212428340) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120901657) (lf 1144034160576233562) (lf 8120901657) (lf 8120901657)) (node (lf 8523800679) (lf 972881983049498644) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 138547525812302) (lf 10805715085) (lf 10805715085)) (node (lf 94905178115550791936065562) (lf 8855419040162426601526) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622460577) (lf 1044959918052671508) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293449) (lf 1153011675298037792) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 138547391594616) (lf 14698111115) (lf 14698111115)) (node (lf 5973286983) (lf 9371972912422530613306) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 124807858061382) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342663) (lf 1153029268558086192) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120682653817520134) (lf 119854821228590) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192781) (lf 119854821228622) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 720654009731645454) (lf 62129856913489) (lf 62129856913489)) (node (lf 3473785) (lf 140753058463836) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1384601) (lf 963872583899070522) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 9298185932829023305780) (lf 12148170899) (lf 12148170899)) (node (lf 137453652033690) (lf 9371981942711529554020) (lf 137453652033690) (lf 137453652033690)) (node (lf 13872496543863466164312) (lf 720658407778156566) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013707411) (lf 1008926169741606919) (lf 12013707411) (lf 12013707411)) (node (lf 139650796044470) (lf 9298239977124063477814) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876069) (lf 1022408385615937568) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 882809991307231264) (lf 3277079) (lf 3277079))) (node (node (lf 270363) (lf 1144013269854748718) (lf 270363) (lf 270363)) (node (lf 15638077641) (lf 1135019264605536332) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 6493893502061884063756) (lf 1958125) (lf 1958125)) (node (lf 3424599) (lf 107758314094652) (lf 3424599) (lf 3424599))) (node (node (lf 335909) (lf 138546787581998) (lf 335909) (lf 335909)) (node (lf 1080987069898653840) (lf 131949449314382) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 141303419117745) (lf 7674638246268285353998) (lf 141303419117745) (lf 141303419117745)) (lf 9060073477)))) (node (node (node (node (lf 1204359) (lf 131950321729582) (lf 1204359) (lf 1204359)) (node (lf 11879669925) (lf 8412553066105004310580) (lf 11879669925) (lf 11879669925)) (node (lf 12544308436063285182484) (lf 1026938370838528086) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2007219) (lf 1153035863346249742) (lf 2007219) (lf 2007219))) (node (node (lf 9887797105876965343236) (lf 963882476215304199) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3691307031) (lf 918834384776822838) (lf 3691307031) (lf 3691307031)) (node (lf 794711) (lf 1022431474018287628) (lf 794711) (lf 794711)) (node (lf 2089087) (lf 140750240268310) (lf 2089087) (lf 2089087))) (node (node (lf 819738705199775878) (lf 123154362990688) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 5167947843) (lf 1080966172667134010) (lf 5167947843) (lf 5167947843)) (node (lf 128108608413863) (lf 140748629434406) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 936838887815741476) (lf 3457327) (lf 3457327))) (node (node (lf 2886000675) (lf 1144016568389681198) (lf 2886000675) (lf 2886000675)) (node (lf 44535388872717) (lf 1008918474770874444) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 8560226075896518934540) (lf 7315693645) (lf 7315693645)) (node (lf 3359079) (lf 118760007237720) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1220741) (lf 1026919680013271092) (lf 1220741) (lf 1220741)) (node (lf 61026184060967) (lf 981883680853704756) (lf 61026184060967) (lf 61026184060967)) (node (lf 972895731106496662) (lf 8855464095949909688410) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389566517) (lf 1153011674492731412) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288473615) (lf 119855693643854) (lf 3288473615) (lf 3288473615)) (node (lf 991287) (lf 1135007169977630774) (lf 991287) (lf 991287)) (node (lf 6510321753) (lf 140752723230734) (lf 6510321753) (lf 6510321753)) (node (lf 1157564759124345056) (lf 84668569845786) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 14563877015) (lf 126452897874022) (lf 14563877015) (lf 14563877015)) (node (lf 98531217785703672605851654) (lf 9298140900131284402234) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 127558583386172) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408193) (lf 882802288551755824) (lf 3408193) (lf 3408193))) (node (node (lf 125905424130211) (lf 8053702702) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436465223) (lf 9372081008709192351820) (lf 5436465223) (lf 5436465223)) (node (lf 7584210991) (lf 855766402102116366) (lf 7584210991) (lf 7584210991)) (node (lf 3506545) (lf 1153035867104346182) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1106053) (lf 100063611633669) (lf 1106053) (lf 1106053)) (node (lf 16174686377) (lf 8855419039062914973748) (lf 16174686377) (lf 16174686377)) (node (lf 123159866687688) (lf 1026943868396666976) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986798647) (lf 7969930269934786052116) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 1008923973201428566) (lf 14027071633) (lf 14027071633)) (node (lf 1126004372998078618) (lf 8486511180285328752694) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709555343520) (lf 1022425977131155478) (lf 123709555343520) (lf 123709555343520)) (node (lf 3244301) (lf 855780696961450016) (lf 3244301) (lf 3244301))) (node (node (lf 10805797013) (lf 1144052852743716988) (lf 10805797013) (lf 10805797013)) (node (lf 7047028805) (lf 1080966173204283450) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 1044959922079203408) (lf 909421) (lf 909421)) (node (lf 3490125) (lf 1153035865627951152) (lf 3490125) (lf 3490125))) (node (node (lf 127005875298467) (lf 123153356161070) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553901283135817486237712) (lf 123153356161102) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 7674566188674247294990) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3391869))) (node (node (node (lf 1138699) (lf 1008908577555300359) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 9298194940028278063156) (lf 12550824099) (lf 12550824099)) (node (lf 6510321755) (lf 1144039658134372452) (lf 6510321755) (lf 6510321755)) (node (lf 1007675) (lf 720658409925640214) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 1035947770123173978) (lf 14161207443) (lf 14161207443)) (node (lf 499745) (lf 9372080996614564446262) (lf 499745) (lf 499745)) (node (lf 107598678076771388835266596) (lf 1022424878290599968) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457315) (lf 1044939577892864032) (lf 3457315) (lf 3457315))) (node (node (lf 1812127759) (lf 963870381587218478) (lf 1812127759) (lf 1812127759)) (node (lf 5167996995) (lf 8412679180088710447180) (lf 5167996995) (lf 5167996995)) (node (lf 1941675) (lf 6124985642184786214924) (lf 1941675) (lf 1941675)) (node (lf 3359067) (lf 140750776483900) (lf 3359067) (lf 3359067))) (node (node (lf 11879653543) (lf 7527091336166825705524) (lf 11879653543) (lf 11879653543)) (node (lf 712787) (lf 139646433427534) (lf 712787) (lf 712787)) (node (lf 9445818464107209818288) (lf 882783596854083598) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 102258474074119))))) (node (node (node (node (node (lf 286731) (lf 5234868231) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 8412535051706494795828) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 8855419057754612645974) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 104463134851086) (lf 958515) (lf 958515))) (node (node (lf 9597722763) (lf 1080966174210916410) (lf 9597722763) (lf 9597722763)) (node (lf 4094074901) (lf 1144013269855305780) (lf 4094074901) (lf 4094074901)) (node (lf 68725718605901) (lf 1144040757646000230) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072701) (lf 792716003963699222) (lf 2072701) (lf 2072701))) (node (node (lf 3556974613) (lf 119854821228551) (lf 3556974613) (lf 3556974613)) (node (lf 4765294659) (lf 8412634134196832010298) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1044959918857977888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 7969930276531855818784) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 1135007169977434158) (lf 1318945) (lf 1318945)) (node (lf 6107521035) (lf 9371909871923351961676) (lf 6107521035) (lf 6107521035)) (node (lf 1859787) (lf 1153009474932572172) (lf 1859787) (lf 1859787)) (node (lf 3539291) (lf 118753430536252) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597579) (lf 138547525812270) (lf 1597579) (lf 1597579)) (node (lf 15906250893) (lf 9371783757939645825076) (lf 15906250893) (lf 15906250893)) (node (lf 5973401623) (lf 9372026971011221946454) (lf 5973401623) (lf 5973401623)) (node (lf 1859795) (lf 6051252713483388846100) (lf 1859795) (lf 1859795))) (node (node (lf 1679501) (lf 1026932874152804428) (lf 1679501) (lf 1679501)) (node (lf 135802505322647) (lf 8486421108292781178934) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523571287) (lf 1022405085873045518) (lf 8523571287) (lf 8523571287)) (node (lf 1153061709118619886) (lf 8560262110191096102934) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1677910037) (lf 1035953267681312868) (lf 1677910037) (lf 1677910037)) (node (lf 125907571876035) (lf 8265105217603160948794) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076843046387410583718) (lf 96763667775536) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277107) (lf 1044925280483508260) (lf 3277107) (lf 3277107))) (node (node (lf 11476967587) (lf 1035940071326973998) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114947084) (lf 1026932873280389196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974509) (lf 140746884349964) (lf 1974509) (lf 1974509)) (node (lf 3359083) (lf 7674737355146901635140) (lf 3359083) (lf 3359083)))) (node (node (node (lf 188423) (lf 1135006071070359604) (lf 188423) (lf 188423)) (node (lf 91277957880799342247591950) (lf 98964100202548) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1777753) (lf 1035947769116541018) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 882786895388966932) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288604689) (lf 126452897726542) (lf 3288604689) (lf 3288604689)) (node (lf 11511308763640348606488) (lf 8486466144289054965814) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 6510223393) (lf 1022407285298987028) (lf 6510223393) (lf 6510223393)) (node (lf 3514795) (lf 1153035864151556122) (lf 3514795) (lf 3514795))) (node (node (lf 6107127827) (lf 1144040758250029158) (lf 6107127827) (lf 6107127827)) (node (lf 1035937878814244998) (lf 1008908579166224442) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608659625) (lf 1022431477776384068) (lf 128108608659625) (lf 128108608659625)) (node (lf 3260741) (lf 1044931877553012784) (lf 3260741) (lf 3260741))) (node (node (lf 15369314469) (lf 1080981565829988398) (lf 15369314469) (lf 15369314469)) (node (lf 100949364581849158054887438) (lf 117655797940302) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735087) (lf 1153003977508569102) (lf 8523735087) (lf 8523735087)) (node (lf 3506547) (lf 972891874896052304) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1187973) (lf 1144014369970962486) (lf 1187973) (lf 1187973)) (node (lf 3959873587) (lf 8855446060660679245876) (lf 3959873587) (lf 3959873587)) (node (lf 123159866572952) (lf 1080987063925211232) (lf 123159866572952) (lf 123159866572952)) (node (lf 16577781975) (lf 1153049057888632852) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 1080981567239487574) (lf 1812111379) (lf 1812111379)) (node (lf 8389107771) (lf 8486529194683838267446) (lf 8389107771) (lf 8389107771)) (node (lf 843875) (lf 792718203456716826) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 1153018272367902752) (lf 3195157) (lf 3195157))) (node (node (lf 87971266199692) (lf 981883680853491758) (lf 87971266199692) (lf 87971266199692)) (node (lf 14027399367) (lf 9372080998813587701818) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 140752723837016) (lf 909411) (lf 909411)) (node (lf 3244369) (lf 107764890763324) (lf 3244369) (lf 3244369))) (node (node (lf 1035927981061849222) (lf 1135032458745249838) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132506252353741) (lf 125352379449422) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363505) (lf 8560027918612425900046) (lf 141303419363505) (lf 141303419363505)) (lf 3539325)))) (node (node (node (node (lf 548899) (lf 119852807602183) (lf 548899) (lf 548899)) (node (lf 3959775267) (lf 9297978767246163886132) (lf 3959775267) (lf 3959775267)) (node (lf 6241853523) (lf 8412724221582542372950) (lf 6241853523) (lf 6241853523)) (node (lf 811059) (lf 7969885230639977381902) (lf 811059) (lf 811059))) (node (node (lf 11476787339) (lf 1135009369739460666) (lf 11476787339) (lf 11476787339)) (node (lf 99517749035156) (lf 8043618185729653817398) (lf 99517749035156) (lf 99517749035156)) (node (lf 8389369933) (lf 9372081028500401651824) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 972859988790181910) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 810731505810817156) (lf 1144034161180262490) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 14161584323) (lf 9298077849736501100602) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1022435873675477028) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 8560262115688654241824) (lf 3260711) (lf 3260711))) (node (node (lf 15100813465) (lf 981886979388424238) (lf 15100813465) (lf 15100813465)) (node (lf 14698504387) (lf 8855419052257054507084) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 140746884087820) (lf 1663147) (lf 1663147)) (node (lf 3490145) (lf 140753058463804) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 837768495797583924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280492531852) (lf 8265060178308352278580) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 119311441748119) (lf 8412724223781565628506) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 7674566191972782178324) (lf 2007157) (lf 2007157))) (node (node (lf 79174434898054) (lf 1080976069815566412) (lf 79174434898054) (lf 79174434898054)) (node (lf 1107989974220161174) (lf 9371864823832450269238) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1040475) (lf 1022424877082640398) (lf 1040475) (lf 1040475)) (node (lf 1148555360443678910) (lf 855771900465643546) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2214797333) (lf 125353386246244) (lf 2214797333) (lf 2214797333)) (node (lf 1026930679425286276) (lf 9298122885732774887482) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 140754334122032) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391803) (lf 91265639612454) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 1144026463994478638) (lf 1351717) (lf 1351717)) (node (lf 1062963875027697860) (lf 1035940072535146572) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980484301) (lf 7305577264003856629774) (lf 16980484301) (lf 16980484301)) (node (lf 3539307) (lf 1153035866970128452) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1237127) (lf 837769595174993974) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 8265105214304626065460) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 9298239996915272777818) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 1044916484390223892) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715087) (lf 8926462030) (lf 10805715087) (lf 10805715087)) (node (lf 11585104750433446281258) (lf 8265123229802647207990) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332287299617) (lf 1022425976996937748) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 7231862355198526914592) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 1135039056553410672) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 8855464078357723643962) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 140752723673156) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227975) (lf 140750240481328) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 1026940568519524398) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 1026940568519524430) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 693632414114856974) (lf 17114718439) (lf 17114718439)) (node (lf 3408249) (lf 140751447752784) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1253521) (lf 102259816349703) (lf 1253521) (lf 1253521)) (node (lf 12282405043) (lf 8486529193584326639668) (lf 12282405043) (lf 12282405043)) (node (lf 104576584816600607743361050) (lf 9372081019704308629600) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147497) (lf 693636812161368086) (lf 8121147497) (lf 8121147497))) (node (node (lf 3422773267) (lf 1144031962157006934) (lf 3422773267) (lf 3422773267)) (node (lf 140200551866551) (lf 9371972910223507357750) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892579) (lf 1022435873004388378) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 87967104729120) (lf 3162391) (lf 3162391))) (node (node (lf 10738630796) (lf 1080962874132037678) (lf 10738630796) (lf 10738630796)) (node (lf 14564270277) (lf 1026932871938031692) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 140753059471464) (lf 811051) (lf 811051)) (node (lf 3424597) (lf 17181425724) (lf 3424597) (lf 3424597))) (node (node (lf 335911) (lf 1144040757645852718) (lf 335911) (lf 335911)) (node (lf 1080987069898653896) (lf 126451891093582) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419314385) (lf 1153012773601722382) (lf 141303419314385) (lf 141303419314385)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 125353386082350) (lf 1335429) (lf 1335429)) (node (lf 1400971) (lf 7896044232040197341236) (lf 1400971) (lf 1400971)) (node (lf 6241689621) (lf 9298167937122211463254) (lf 6241689621) (lf 6241689621)) (node (lf 2056437) (lf 7969930266636251168782) (lf 2056437) (lf 2056437))) (node (node (lf 7453250302387237781643) (lf 1144016568994218042) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098977826827436180) (lf 837769594302578742) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794715) (lf 1022401787203895308) (lf 794715) (lf 794715)) (node (lf 140754468946164) (lf 936853186164686870) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 84023517546404981246148614) (lf 1080987064797626464) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8338874188302428700867) (lf 1008908577555464250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1022435873809694758) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359023) (lf 1153049058693939232) (lf 3359023) (lf 3359023))) (node (node (lf 2617548835) (lf 1080966172666970158) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 8412724216084984234060) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389533805) (lf 7969885229540465754124) (lf 8389533805) (lf 8389533805)) (node (lf 3424613) (lf 140750777466950) (lf 3424613) (lf 3424613)))) (node (node (node (lf 303109) (lf 981883683739484212) (lf 303109) (lf 303109)) (node (lf 26941189349415) (lf 9298077846437966217268) (lf 26941189349415) (lf 26941189349415)) (node (lf 118211661586583) (lf 9298167939321234718810) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131061) (lf 7231862348601457147924) (lf 8121131061) (lf 8121131061))) (node (node (lf 1187857) (lf 1144026464464650316) (lf 1187857) (lf 1187857)) (node (lf 8120623157) (lf 1026920777310126134) (lf 8120623157) (lf 8120623157)) (node (lf 1040463) (lf 124804099964942) (lf 1040463) (lf 1040463)) (node (lf 141304224686305) (lf 792718200839471130) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 729113) (lf 1144039658738401380) (lf 729113) (lf 729113)) (node (lf 56630151028807) (lf 8486484160886587736122) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227529) (lf 124807723647036) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522875) (lf 140748629180454) (lf 3522875) (lf 3522875))) (node (node (lf 10773348927599102173188) (lf 125351037091886) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1062962225558880396) (lf 9372026965513663807564) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211047) (lf 5903633721598635327502) (lf 7584211047) (lf 7584211047)) (node (lf 3441009) (lf 7969930297422576746566) (lf 3441009) (lf 3441009)))) (node (node (node (lf 335889) (lf 981884783385329718) (lf 335889) (lf 335889)) (node (lf 7583703081) (lf 8265123228703135580212) (lf 7583703081) (lf 7583703081)) (node (lf 103972048137830297584074776) (lf 9372081016405773746266) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800663) (lf 104463537504276) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456909) (lf 139646903238734) (lf 11879456909) (lf 11879456909)) (node (lf 11585104749883086422042) (lf 981884782378696758) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345441441) (lf 1022405086409916438) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326217) (lf 6494001599448057430048) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 138547525812344) (lf 14698373275) (lf 14698373275)) (node (lf 7047028807) (lf 8855473085556978401338) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 1044959921408114758) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375437) (lf 1153030368069730352) (lf 3375437) (lf 3375437))) (node (node (lf 88859811120685952419553286) (lf 1135026961187029038) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62127843418129) (lf 1135026961187029070) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913457) (lf 855771899660337166) (lf 62129856913457) (lf 62129856913457)) (lf 3187075))) (node (node (node (lf 1646745) (lf 981886982274367546) (lf 1646745) (lf 1646745)) (node (lf 12550856883) (lf 9371972909123995729972) (lf 12550856883) (lf 12550856883)) (node (lf 137453651968154) (lf 9298240002412830916708) (lf 137453651968154) (lf 137453651968154)) (node (lf 1024123) (lf 855771900197208086) (lf 1024123) (lf 1024123))) (node (node (lf 14161191059) (lf 1008926172358901850) (lf 14161191059) (lf 14161191059)) (node (lf 17047216314) (lf 9372026953419035902006) (lf 17047216314) (lf 17047216314)) (node (lf 57731139018789) (lf 1022413883174158368) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326231) (lf 936853186835775520) (lf 3326231) (lf 3326231))) (node (node (lf 2214780943) (lf 837769590141796398) (lf 2214780943) (lf 2214780943)) (node (lf 15638143177) (lf 1144026463994495052) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 7305550241306580729868) (lf 1941731) (lf 1941731)) (node (lf 3227993) (lf 140750642249788) (lf 3227993) (lf 3227993))) (node (node (lf 401449) (lf 139646433427502) (lf 401449) (lf 401449)) (node (lf 1080987069898621072) (lf 1135039055815114830) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464107210014928) (lf 792711605917188110) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 98964972404743)))) (node (node (node (node (lf 1335431) (lf 131950455947310) (lf 1335431) (lf 1335431)) (node (lf 11879669901) (lf 8486340042399976734772) (lf 11879669901) (lf 11879669901)) (node (lf 12544308438262308438036) (lf 1035945570093285462) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2023651) (lf 1153040261392826382) (lf 2023651) (lf 2023651))) (node (node (lf 1207006482650996740) (lf 963882479503720524) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 105015642841239) (lf 7896125297933001785398) (lf 105015642841239) (lf 105015642841239)) (node (lf 8523620431) (lf 1022435872064864268) (lf 8523620431) (lf 8523620431)) (node (lf 1720444884832141422) (lf 891795195766030358) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 963853893275631750) (lf 1135030260326170720) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5167980613) (lf 102262635085882) (lf 5167980613) (lf 5167980613)) (node (lf 135805189808295) (lf 124806381404208) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506479) (lf 972867685371576356) (lf 3506479) (lf 3506479))) (node (node (lf 3422871587) (lf 112155421147182) (lf 3422871587) (lf 3422871587)) (node (lf 51132727140365) (lf 9298167931624653324364) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501005) (lf 1153035863212032012) (lf 8389501005) (lf 8389501005)) (node (lf 3408231) (lf 140751985426520) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1351813) (lf 1035926879268028468) (lf 1351813) (lf 1351813)) (node (lf 61026184060943) (lf 1008905279020580916) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108004270019068054) (lf 1026940569861783642) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 958565) (lf 792714902304587796) (lf 958565) (lf 958565))) (node (node (lf 5435957263) (lf 119852807864327) (lf 5435957263) (lf 5435957263)) (node (lf 991285) (lf 1144014369366589494) (lf 991285) (lf 991285)) (node (lf 6510321745) (lf 140747018821646) (lf 6510321745) (lf 6510321745)) (node (lf 141304291786976) (lf 1044919782925107226) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 10805780629) (lf 1135033558995271782) (lf 10805780629) (lf 10805780629)) (node (lf 98531217821732469624815622) (lf 9371927876426256826426) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 17181728828) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522881) (lf 891809487940714544) (lf 3522881) (lf 3522881))) (node (node (lf 12148056227) (lf 138546787237934) (lf 12148056227) (lf 12148056227)) (node (lf 44535523106831) (lf 981902372551442510) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 7231799294908138962958) (lf 8523735143) (lf 8523735143)) (node (lf 3539313) (lf 972886377337913414) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1187975) (lf 100064484589622) (lf 1187975) (lf 1187975)) (node (lf 16174686353) (lf 981883682867068980) (lf 16174686353) (lf 16174686353)) (node (lf 1008925627905540248) (lf 9298185957018279116896) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986667575) (lf 8560226080294565445652) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027202705) (lf 1008923973335646294) (lf 14027202705) (lf 14027202705)) (node (lf 1126004372998013082) (lf 8855446061760190873654) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 140752589619360) (lf 1022435872735952918) (lf 140752589619360) (lf 140752589619360)) (node (lf 3260685) (lf 7231916398394055458848) (lf 3260685) (lf 3260685))) (node (node (lf 10805797005) (lf 1144052852877934716) (lf 10805797005) (lf 10805797005)) (node (lf 5973352521) (lf 9298239979323086733370) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 140752723771472) (lf 893027) (lf 893027)) (node (lf 3359055) (lf 972874282710007856) (lf 3359055) (lf 3359055))) (node (node (lf 819747502366670982) (lf 1135030259721961518) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 101553901350691461298454544) (lf 1135030259721961550) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 7969714093854136991758) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3416479))) (node (node (node (lf 1006739467) (lf 1008908580172857402) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 1080962874669400116) (lf 12550824083) (lf 12550824083)) (node (lf 53332555817037) (lf 9372081021903331885156) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072827) (lf 8560009908611962896406) (lf 2072827) (lf 2072827))) (node (node (lf 12013756563) (lf 1080983766262743130) (lf 12013756563) (lf 12013756563)) (node (lf 4094042145) (lf 918836583800078394) (lf 4094042145) (lf 4094042145)) (node (lf 134705812644037) (lf 1022425977802244128) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178789) (lf 140750240350240) (lf 3178789) (lf 3178789))) (node (node (lf 221207) (lf 981884780365135918) (lf 221207) (lf 221207)) (node (lf 6107537483) (lf 8486466156383682871372) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 7231790286609372577804) (lf 1958115) (lf 1958115)) (node (lf 3391835) (lf 972891874627551292) (lf 3391835) (lf 3391835))) (node (node (lf 15637749927) (lf 819754093462863924) (lf 15637749927) (lf 15637749927)) (node (lf 745555) (lf 1144052852273938510) (lf 745555) (lf 745555)) (node (lf 9445818464106941382832) (lf 1044913185855340558) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 102263641554990))))))
set_option maxRecDepth 524288 in
private def p29179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19dc3f450d9891e21a286bc6390b361a2e33b868aa1ab3c841448e50a1a700ec02083e70771434601e803f1996342e1448d0aa19f02ac12550cd841640e2346c6770d193fbe1058feea05f0bbc86147e98d1640bc3f447618f761d82835c67720d61a2a865c03b007e4312864c71d0e651f163e983fb0f89431e1af90b48e37170c32e81d10e36092a38bc7eb0e2d42d685a805aa18b085411950c38b9a1aa2860c0ab1c0542fe2e585228f331eec3cc50bd8d021a1417b46d18f961b4402d50bb87be426e84d805aa13f016c84f81b0a1731e5c3e987e08ddf1f5c37747c38fbe1f0c30946e78fb21b9a85bc05b013642d636d86cea16710ac1e288ba894f123c5c444a5894a12442498495179512962538be1094a3062253c4a709562f02858cc0d09322f62857d0af08fa120c5cf50af986e12245c943ed87da01ea856c7d30f8b1f1430947778f961dda371c7d70dc542568569095181542b625384b117ad42ae2418bbca1531d9436dc7d90db5429e17b82aca14b050c06d807aa147037403d50a1814a08c284fc7010d9d426e84d86d0a13b0f843bb909b8f961d9a381c7cb0e05426649a893700f542562558bc88efb1a0c23b84750b061df2849d08f08f2164420584092107085c53fc213005d29ce06e819300ee0fda3a0c27f04fa418239bc7370e821e1a511c6810cc2173c35447a381b6064a3bac7d30ee9100620090731445100620090828e5b037c03d447f8e821cda200c401150e11fc3d1909914bd11fe2008a870b6628d424785ad08fe1cb484947a38956291a396ca73146a210c20483310af30c8c7d9440185ce100223dc7bb0f4510062d98a3508fe15e42ba86a70c4229fc3328a0d04ce4204528864b0b5a29cc31c867d0b2615ec34790010fb610043f58a5f0e5a426c23d4a7f8af615e4243847314bd11fe23f8a8714fe424e2578a5e94ff16c4849847f150e41cc511857b0af22a1484a85a714fe16e484e8a51080611ca3f4c7e90e5a1a7e33c869f0c1a0b3a84ec7db0fd61fa423f8a870cf2195c34f50938b622a14247909288ff11fc841c5b1150911fe8398a2308fe297c173867d0b2625c4105909d0e5a1fac841509d8cfa15ec2bc82d3028a11da84dc14505a142662bd857908e5425e7fe87da8efb1884357447fa0e6288c23f85b1150a42543ed87eb0e5a1df41739004a07319f481c50058cfa05347ef82d10ae2401284ac67d0b261a2431c85ad14e511fe84a8a69090211fc54285af146942563598a85090e424e2d98a34a1231a1434c475f8fd61d7a847c5870c4e11e2841c7db2105423619c8514a117034405850898a5a17727edc68521120b847ed827d04fe4192369c6d300b54226342858f0432086c7ec50878406156228ec51d0aad1eb63d68572a10b173435350838c761a2a840c6630d4d418e342862b04fa09fc831847a8fbb1a140ab847708ea163c31582e28d8b1b143ee507f879a177a83dc5b320f541f610a907b814e08c283cc7eb0ef91e3e2e686ac8e7b0c0c3ee87df0e791b1e363878e88c303e4091445d88ba01dc2305077a05e1c5a839d07320eb29442598a46a0e7410452f84438d0a055c810443d8886188421e50718b8e41be33c86590d3d41b633c868920d71c842dfc6790caa16fc34f46918b3e18ec348506983fe07ec28447a789de13cc0f046cb8d961e9c2b950678ae61f6c3f587a68f0b1b1c3c2477f8fbe1dfa832c39120c70e3c0175061871a0e24017505f8c5a417604a8315020200ba82dc5b1045940ee2d9903aa0b314b428b505789e213cc017475b8f761d6a82ac5af0d31414e2ee90518fba1f7c3da504f9fba1eca826c7170fd61eca825c5b3202d412633c869ea08f13b42d69016a08b029c1174721a05e1fa2364c6c90e411c6e28b871b0f431f4c3d05043841609127f1cfe30ae541062568a46a07f035c130503d8ae61e0c3dd87aca077029c119503984ce0b3a81bc20b04ce0b5a81ac13d023916062c1858108e540ce25b8a46a0631df4817c7eb0fb51c763dd871ca05b02d4059802300de047a815c0f1021d077e02881dea053016c39586d38f621b4a813c27b0c5a03f4157502586160d1a28cc0510a32078214cc03f03f606940e6428f851e187414c502380a207f40ef5021880611d207ac0f701ea18b280fc27105b5407608e866b023d406e1b383f2a03314741b59012a02f1a1410a8590a0270144809501587161642809c1e3005a0d22808cf170bb23c2a807c15d052d40360b182968f5315cc28b87a90fbe1e7a380c7d90e01402e0fd8051034a078a804c05103fa07923a6c7d70e99401e1f1807aa00b184423746958cfe16a43218694a0070dd403d50018abe1a3c398c7db0d961cb43e082cf0ade184a2afc55f0aca184c16787c50fa61cc27ffc06f08bd3ff63f5872c87eb19e4133865905ae3fc434f43ef87de01cc1fa450789da141a7fdc66b0c593fe6341838b08f13fde33f85af07161a6c30d84788e7f1b2439f4ff5829a0b5a7f9c329005d3fae16886071fd53fc63f6872f8fbe1cba7f7c265059d3fb61918f749fd70b4c2b2868a9fd30dc42ac42df842a0b7a7f3c27705f13f962b987ed1fc71f7c3d44fe18c62167c3454fdf8cf605341694fdd8fd61fa27edc4790c560b827ecc4790812102c0174fd786220d322a9c6650d5d15462a880790aa5) (ReplayFast.packedGroup 6 0x1b2a8b3c0ab0b9209228b2c7250fb544d603c807508cd42362c782309fd7099c1684af7827a04823e9cfeb0fa642343598af6a0bf1a8c350905f202d44760a1846700e6064a55cc1cb20752aa603783f8941709c414947d395ea1f4c55c861b08ea0514239858f06f215ec8a08aa9091e18ec2cf86890fc61d6c3cc911d02ae2a5489582651416191c87e8ae88fa72bd455c8af7226a123c554914108061f4a89ad11d0c761a343ed8ffd0fa61a0c20190210cc611cc0a285830b0e1abc316826305b244d28b1c13b023945860e585ad0a1d457e2b18688a2bb19148aa515b82ae3f6a8acc38b2271455e0ab8ff8a2ab16c434d515387fa10628a8c21505b5453e138862ca13716cc05383b885071dbc856828308350f7684d83dca29b02641d4514b8fda1b1434451498b3618e43445147811e02d28a2c215203d450e0df822ca2830e2c239513f861e0caa89ec6612277173c35351398b66029c1da51378e9e1d9a89ac2d1152944ce0558e0aa2631c84345512f8ee61f92896c26505d244ae345909705a144a62e7866106d20ddc290512782e23a72892c1ff03bd448e07c901c95732ae42568ad4a11b423456f47af8f5e19d4890c7910f99442e2958674a00316a48854feba0022bde7f58af6a00340043e9511f8d8a1f3a800d0012101447617582e714162a5488dc157223309c488bc21505c1445604680b4a22714bc08ac59d022944460e58290a21f40c4347510d822e1bbc366510b8c86141a884c08d2115441e04680b0a20b062c78a510389f2440620c90ff8ee61e6a849c59f0d1142362508ab8a05f034c059502d8b5e1a4a800c583157212b43eb8ad49feb08142aa4fef805604727f5c4b715713f6607c811c8fd718d422886748fbf167c246906c8fb310f421d840702391f5e20184728fa72b242598ab88fa308142ac47cb81a202ca3e4c30b0691045619184f88227044c08a87c780221b323e0c44b0ce91eee34190928f7319dc80040af809a02ba2b0c6831fb1157e2b0855e8f6319dc7f5471b89ce1c6a3d7c65b21191eb633e8ff48f571a0481747a58cfa3fba3cec04f20590b4e33e82d289f3139427c4109806a042228ac4e70a2906ce01b81b2836b00dc0da41b1806e06c2192c0390649026e019809a813b00cc04e409f8066027a08bc047022d02b602280ac83ab01240ea41d38092074a0dbc037036d075e02481d6867b012c19e433f80960cfa19dc04b0675145e27385168edb1f7c3b647958fbe1e52392c7eb0e490c263f583088f231fac3ce46f98fd61be23a3c7b10e8d1c3e3d8870e8e0b1ec438246df8f621b7a3a8c7b10ea11c363e5870c8de71f2c37946e98f961ba23a7c7cb0e9d1dce3c887728ebb1e443ae46fb8f221bea3cbc7bb0f59068e3dd81a28f171eec3dc477b8fa61f423b7c7d30edd1d2e3e987968e771cec3a547698e761dea3aac73b0ed11d1639d87548daf1e2c36b47438f161e92391c78b0e451c463c587108e0f1e2c38347298fb21d1237ec7d70df908463eb821080231f5c008470b8fae1c2a309c7c90c251c9e3e386128e4b1f0430945738f5e15ca38ac7ab0ae50c263a1830884db1c9c13646fd8e4a09b236bc72904d9084638a821083471bf40d1405b8dae016a36ac6d500b51b3e367805a8d9b1b3402d50fd8646167431f83a9013208cc87dc1af09f941662db84e720b10b3e33e82ce85af19f416b42d18cfa0b4216ac67d05a91a2633b86888d1f19dc3474fe18cee3f82237c67b08dd13ee27284fa89fb139427e50ed80a643b2875c04d21d540d60279034a1871a04861508b809a422a85fc4ef217d41f62d9907ca1a7169486942df8d0a0b7a3c7c6810f1d42163409084a1031a04840501d809e407228cc1fd0a3143e60fd81dea0d313b4834502b807a40aa812c0532049416e10a905a88c3013c23050558cfe4152810c6832041407e342901ea03307fc80c41e180a207820f1c05103c5079e02881e68693014c1a4434d80a60d321a3c053068d0d1602983448697014c1a54fd780a63f5a355c6810d551aa634086a88d5b1a0435646a78d021a9a357c6810d5d154e340855283cb01440f244778d0611da23ac68308e90b8e34282e288e71a0c23944798d0611e234bc67f0d2d06b627981ac862f13c418b40b5809a02d2294c4ef0a51047e027811e8247013c0914121809e0482059c04d016502c602680b0821f00f4087411d809e0472284c4ed0a111436276850c8a4f13bc293452589de1492291c4ef0a4514862778520839b00fc0e6432d80820cb2195c04106550cc60208330865f0104197433380820cca16dc68505b50b7634282dc85c31a14170450b89da142a287c4ed0a1d1a6e33f869a8d3319fc34c46938cfe1a4a877c04d21dd43a633b90e8a1c300fc870508f8d06423a3d3c0510f4d1b0e0c58ee680231b0c00840af815e023c0488590a1ef016c08486e70d9d43d64fa82531915086e2c4821b043218b4879c405080e00ba878cf29053a3a127bdcef306023d2218ac3150726008c2064f2f9ef6144c79750ef81a643aa876c311068d43ae04880b0a1d319ec33e8b3ca1cf12dc25a8bc8a1cb014c21e4ed19e0213dc76850e3842a057c11850e180c6007c0e64eb39d6639f40be8de0a1bf3f743c950dd89ce170c32e90dca1b7082c86d50dd83a2145a86dc5c70fd3)) (q (ReplayFast.packedGroup 6 0xaa60248def009638546608cbd22c600ac01480fb03c610dc03c8348854306ac6f2813b009237bc0258e15198232f415182a90542409c21b811e835701246f7804b1c2a330465e81ab086e143421c82a31c1510e60258e15197a06ac66080491bde147c3918123086f10dc21c862c835701246f782a103560c048118df88a1b387c0248def009638546608cbd0f923834809900b203237a42868e2309ee2384225892ca027404c15182a9204e047a809c07700ea0d2480983130552479a815c1392055492e0fe82050a4d449629491250a4149262d583290a1d491e2d98232a41b18cc90640d781ae037c1d95245819e441a2f6c5ed0bd21642921c38b08ed418e31590628c030bbc2a945ff8c0215d42ff52418b4a0f9c2fb523f8276047a91ed03108dd48ee344911f0ce91ebe2dd84e70a621eba91cc7910fb5418e23c839120c548de201843aa46b16b411852338a6a19d28c9c685232548c63f7877b0ce948be3588692a417482c33a51218cea448428a522d84ea03d414b522ba09215ac167522984ee0b6a913c5cd210148963398418a4471e643c1522186e20cca90fc6810cca4876137862ca43719a43164f178b72193429a8f17209148663f88799242f13ec90ac1af0521484e3118290a347468c3f85211839616b4116520f8bba13ec3cac7950f69483629a84f8a4171e543e752098f32463a903c143240b03740c9520384ea042c1495201846a08c40df8217005d47fe29684f8a3471e2c2ee4ab9842a2ae28b7c63d05d21a2a87dc31921f5413e0a282d6a08b100c7fc4fff8b5a45ba78bd04f0bb53b56245863b0d11361e14f90348e4703f407d862c877315d42c183b287630ee42bd83b084fb09f410c82e08e1b00cc06286cc8def15f42c783b48db3191c28746c38e8a1bda12dc5cf0d5d06ce36a872304b50636250818d04a61b648ff418da08a1b642e984bb031a0e541ea86c303663c2c7ae84c51f961c0c22f41b389760f640d946c380e601e41308ee71eba13141b98f6087b3037c1fc41b389763b9c7ae84c507f23ffc7b0418da08a1b642e9818d031612ec77380d723e63c2c2618f1104c201e403a845e831b41142e984bb036606341ec8ee723e63c2a0d9d0450db2174c36181b3031637940c081831d6a3a0407c811f0e0701d48d141b3a08a174c25d81b31b0e131c8f98d9e836703442e9826103fa080410281e9208a027c36e92011e2e3b5476c87030e1a065c0d9520181a2174c130807500f21b6425d84c7098a47cc22f8fca8d87411436151ff893a26c28fec143032541168ff904523f947fe36c84bb08b947f68fe84c3097e3f428fecfcb097a3f3a8fac5750b060ed2822c4bb0ba629ca36cc5d309761b6453991f504a6093c84085850aea41142508231014e267c7e78699091a26fa822d1f504a642042c183cf07aa44e44cf46d9a3ea42042c285750db247f482284c709823f3a822c253049e3c2c80883cf07aa080c822899ea3fb1b648fa913d0ba6062c785901109863c441bb85588db347d412c82530cc6174c25d83ef072a062c8fe83f701a603646f28d8700fe027436c86e30942477a8fec37506ce0dcc78b843b1e22100c33989d5092626f28fcc07900e20fda8fac5d3097647e48f991f51ec20dcc1fb80dd0d8547e62e991f9031647f478584bf1e2947f625d91fb81b6098403a8192836706cc0d8852d056a07528fccf5d097e3d8a829c59720a547de1ab86d0a3eb12ec2628a731dcd47ce06f83f70f8f01e4130424b8b2e18f4175868a84130d842ec82450496082410680bf0f8d47c62bd858f04590ace322869a85570acc31182aaa3df03fc31651ed81a602c28f5c203005203d414691e98a020732002c109000a026a376c6ed0361479e150862ca3cb0d3c23351e38a060cba8f0c1d50e161bfa376c7070dd946968d2809c800f0a2408486eb0dbe1c1404e80070369477e03f80aca3bb13fc19751db810e0334058469f9fba3ff434f51d98c52187c15851d78cfa47543cb87330fe21a7a8eac6090c1e474e8248ff19fe20b3a8e8c2010399414e8298688a39f18ec245868c801b1b4c02d86f50e8a045c006833aa39b122c2428c30a397100c21f476d8eda1f3a8e4d0b909f1471e05e80bb1dc1471606480bf1ba538de01a8039006e38da8e1cd531a2e144c6b250bd81a242f405751c19dca3d7c2678f5aa37f18d43208a86a37b43cc21f51bb8c4618ac21f51b9841609228dbc08701611f261b287c8a36b065c0d851b3808200ec1d951b18d0a09dc7fd51af8c3a0b828d6c13b024146ae06780b28de3042437386f0a3530f2c5c042e384ee0bbc171919685bb09dc17782dca34f16748be51a58dbe1baa168c26505ca0b428d1c06f04c14686189840ca33f0dfc1d4519d839e092a854c0c507c242a404e519b81f2047a8cccb1d07962c2a8cbc66505de1aa2171c58505c51ec617387b0a32b082c7ef519384ee18b28c8c60d2305463e0d784faa31b0ddc2ad518b85d21e928c4c63b0d19461e3228692a30b09e40f0518384161eb28c0c6470c5945fe0a682d4a2fb0c8c27e517b83960a5a8bcc2f922d545de10082608d9302ac1bd824d0ae71b242b951118c8e444210dc21b05c145d6043802ea2e7112c20c5171827204728b7c1cb0a1145b633385228cbb139c32e90aca2d709c416e51698b92) (ReplayFast.packedGroup 6 0x47c20584729d6f07040d64d8b8b2a47fa3d7c65b08961eba3bcc20b07e91bd62e585208ddb4a3c1de929488631b4c3bc8456868b05d475b400d8dda0422003c00d1d0a03e475b800700e2008c05881811be10036006800700f2108c03a834508c63d0a080c10123dd0d160068423000e01e40158429068908d61cf812d80fe04b2006c2350862362c76d800d09aa001c152c07500e2064a096c0b9013900366c58edb1e8200340968f43000e01e403a929908cd003600682359c7e03cc75b800700e208d2110c2210b21003600682a48a8f0ef495242a5806a011c00382a501c6151c79481fb03fe3c647a3828906c243da2a3c5470de93ca608880e321e2045a2a3c035054a347c3698f3d000e01e4015836106a63d1c79f83470a8e4ada6c5c00700e2008c9554d1f80720d643694007800e03cc0788eb71d0a347c9584d2186d201ea68fc007027e347c94980f31d6e03c474280cf2571347e00380f11d0a01cc0798eb7046b008c0be92ae801b031405f8d8b23b637c2003c007001a3d0a066c5d307dd001e0038edb1a3e001c07c8168800f42d479f8d211d0a011c0038f47019a3d041b08143046a0a9421583bd1e520dbc79e830706761d343868d8b02fe4a9a794c01d002a3ca285acd211d0a050c00e801506d23ca603d80cf254534860a1801d002a348479f8369086601ec0c8845e9a4303e475b80071e8e050c11a8e3f006a0a9400e80150056486c79e836f250e01ec6c580b7010247dc36e809d072a0caa361c081018a42d49454235826238fa066c3730d85001e003801d002a00347a18377046a3b6c690807b019a4ab2690c01d046a3b6c09e8d1f82f23a12006c00d1c7d001e0038d8a868b0d1479f40079c7e001c218cf43001b104c7a240079c7e00ac1bb8f45082e3cf48ee832f065613d41ca83771e523c6471f82a501c6347c69091eb1d0a049c00681431db60304003400d9c7e348468f837723d63a1409383951e523c64011801d002a00a4949846308ce02dc87983e91e82003431680ff1d6e02048d29282801b108c71f8e85024e011c01a82a5005210c4333866b1e7e078c1a990f1077a00328f5c13d0e4610d4231423586ee4af2115c22b0afa08d2794ce3f0056478c90d8f3c8d87050c06e92928a37045c361833e854b07e47a381f51e3207bc79481e90052347c69092bb23d6146c0f182a51e754af60a19286a57700ac0fa8f1903f23d1c8f18f3d1c7e486e20b8f4483bf00a40ef81e104f6486a95cc17d1be14ade1b8832ea56b033c05852b386d60d12958c1711db54aae95592af816237c2956cdf1255705dc0b98e8501f23ada8c0c26f23014aa60158305023e108c19d430b86160d9419552a782be3ada945c0c525154a563b387650e9e1b6c94a92a586a60cea951c1831be14a86391811ea53f0a7c153862ca53b03c408f529b8cca1aaa94cc4d71e914a5e1b984d508c94a56004809ca3ef012c8fb5293802a007403d52918026006c03d528f86a60ef41ed528d80de01cc233432d861a0cb28f1c37123c54a2e1ce809ca51304f48cd52878076035403d528585ca1e9239ec24b05d61cf2857c6310d15129e94284a6a15742ac62b44a7a15e122c2535285890a42ba941c0e705120422940c501053149fe0cb8049213d49f602483570a261b5438881d4a4f701d403c832f0056043a93cc02d00520cbc03b810ea4ef01cc038832f24eb00b40e6475181f240d20dac1eb032e06d2000c7510da6000419d527387ee0fc4938c5a5076d400e06f9002a4df191432181cc999f0bf46994cc99992144c667526d8852338a935c2fd0602347a934c08d20ad49962c49264a4cf013c02891d8996702ec65952658466342c11852638b62186434d526180ca0184233525f850e04c4084525d8d620bda92dc78b0f054966277925906462ecc5d7c52d175d496629a852f06462eb264ecc9d1a9a0d646ae428b851646d292bc5f10aa1495601f803b0465342e27684f323a1332e6858ccb050a331a685c2871a1532761b0835d1a8d1b9e06080c91939001636886cf0dba1b9c00240d181a2098280cc5d92031494e667842919853c5e2ca8f16886f109421b4a7994e214bc53c4c63857a281262cd25318b214d463152538a5e14c462d525189ee33f2927c61f0c4e13bc2788347088149366b786731acd3ffe9268d051ffe340a926d24d099e13346b1524d9ab6132c6ac51e789da13cc10181cca20716741919102a04f13b4278832ea03308ec0d95013853a335a7ffc4c91a01238601e88e09c1b0db419740d981b20fc26f4c4b71781330668483011a5924b60fe81e091c303cc0449056908b1ac484247c981be0fda28fc6430d3514760aa8151005d14362dc864d209114163238ffe89ff0dac28641ab808e06ac6e3443786be130c1de833b226e0f6a0d5c04b1c2a06ac21b86470552387c282836b06ca388c27f8e0c8a0b191c0248def0096385421c8e0d0a1a388c27fc5051bd210541468db2886f012c70a84370552387a21bd02b1b66012c70a84151c1a0d948158db30356012c70a830b087213fc21b8e228a1b07fc28e45058ce613dc496443986160cba21bc1ab0ce6211420a82891c1a37a4282832e8357012c70a81ab055304f421982a186d2118a0d5c1ab1bca04ec0248def009638546608cbd05420aa428f87230239))) (q (q (ReplayFast.packedGroup 6 0x283a9a2d119141d29f65408a8514a629243d78a7c9b5b38940c18daca663085435991452596283a83fcc531d0b0af456c4df185fa05e40bd8e851be2047403791069e8b16ec83f4dd39ce6060c6e94db982f205ec6dc4a0f941e2a1415a8af8941f0af45074f439e8a3b6c26b815d26623d0a9a1c47508ee18ac2c782e08a0f191c283534194c20afc629533f991631dc2978c80990b14d46424e55882e3952999cb8509662dd2120c2410d714c8663f92238c7e0c8c9118d2b87fe34aa120c241042a16c48ae8f3f0d3631e430e82e126422edc8df907ca64305144a9821524aa456c62883ff09060dfc23787830f321d6c87e4241a2ba0902695c37f08dd090610a85b11e7e1a6c30e82e10482093c0ab814f237e4c8496c80790402081499f83330466057c695933317760c8c17e8f009a5714d469582fd1e2534ae69587b70e964834191932aa5b340fc96c533f80f20814199933f0a6a4ccc7f68bbaa67f3e2c995848326514c8663e82bf14ed46fe81d8f538402088c130927701be0ec22d5c5950a6a3cf49064241842a16c434d861d05c2051479f925520b608c40d7829921c241f4871915b014a058488382410b56094c4fb89af13b23cae2418f528b5716548df85ab1e560c8c5dd89af241f14d42de920e9e7b1e542ee4f2b8b2a46fc27e874b0f6e34ac17e8ee49a57165499985350bba16f44d7848313b116ae7a28e3f2666105c29a8f3d24423d1a120c9e917564c8462182530b7a16646958f2b1bee09042d55223a44613f299ec11d26770434149430d861a164299cc575266f160c1d75335861a0cc27a9c63f0b2a14d41ff832306fe3d4c27c533398aa120c5dd53219886120c5d54f53a44611ba693c5bd0bb916ae1ff848306fe349c99045078b56141c7a985088387070c0175331882638fa673c67b19ce4c82997c30d0655390676e815d1c814cb602d875507b539067a68e411dba104c26b8f4aa6572eec15f8a38a653298c993c2bf18a94c5e98b8a87056a2bea992c141021d4c8e0298343005d4c8681e846ea63f1e443d9531d827a047a97ad2f508e54c6e2988c74a633025404483b4a62f0afc98ac2bd142148261ff846e8edb1db433a506987620ed402090609fe70e7c3764a0f857e283a7f4d0690a123fa428747af8c6a1eba7a9c1c31fe5390e7af8e43082a3d4a8d1c5350c6616548d1850d049e1fc4904822ca427185490953138b4e4c1c8a1c21322854c4612991a2a61f445405a808f05c14c3629a91a4a617435c3ed8ffd1fba18e42cd912b05a618342b590488bff093c2ff50658b3618e427d47018c5609d483284788487082c27d84f90cea0b0c162835b03621bfc380870b0d9e094418180bb2372090c2e181d4a34b16f48d253098b4e0f9c053903b076a06fc8305307a602147423a847708164c161c8802ea60707740d6530188120e3c23952ff8716029c2d983b6a5f70854138903b037e4bea97ec03f007a0a3a97dc21520fa40ec2d9820104c200fc02f874123fd4be601f8290862700b418992cea5ef06fc0d652f58c4e164287dc3e7014e1bdc1d890fb20754bce2d980a7046208ac0b786f7038a0434803c3e9200d4bbe97792f18c5611ca977c47708e6186c2048291037e1472976c2fb234515ce1c1857322cd4bae2d392e9842a08b2973c28f044605ba8d1c5b90b2a143429a91a2a5cb465c2c292caa5c70b9c10590d7212e40e2970c52f21b91966173868b0fb63ff432c90390ad644c296fc7db0ad64afa914c215245142261299088a5bb100c8a052db85ee0be410a815704ee0b828e8c5b3248e474411852d98e060984087819102dd44c6898904887db0fac1f652d7a2de425c8c552d58a5a4372364c5c90d91044e0238112a59b09dc88b421b8d0a086a2c5c58b2599452e2cb914a8ddb0314376527d83e249f2000c04b0001454e31d9152a34b165c8d241df8f4e077a8eac56723a94b3e2e792cea58716e483752838b464b0a851c04f21454606098928289d713b48c0428b83d60a2a184c4e90611068e27581a2a5a70dbc231451f8b56147a8f4c20323d14a5e0a19296a53b04e494e51b583d646d2906c595241949962bb92649b0f03ec6c351df8172477a8e3c0bf238d471606591c4a06f19f481b47ab8cca1eaa0d5c045035510e61b2843884b7198412d51618c8e4582968c36721d943e60d290f8a04b0d94812522da43e1994187922d005d4b3e3309124a59b040404a815aa5970bbc914514ba29641ba94ac27525291d068308741029e0b82964c7350f0a11ba963c145222d4b1638e916694ff029c276838b0f760edc2c8815102aa0ca453f52c38d621a62960c47f0fce1a3295fcffd059d492632381cb2076492410b8213005e09d40858296a57b15742b291d2a57719a429452b986ee119a958c3750be64abe102855aa55b0dcc23152ab8b5e1a6a953c051005e077408e40d381a6441a952c5a70bf54a8e2ba85850459400e1029002a53302540498590a52b09cc017415982b200ba90dc59f06fe121c1d150a38276428a8a7c685229d47fe88b901723df054c0a79056a3d707742915153891e454a8eec37b0745469612985dca1e313c427786270c3e10ec85ac367068d303685a8bcb095a303285ac4b309522f624dcc5cf137110b60bf842c9e7f16a428f4f298b62187434d4f198276) (ReplayFast.packedGroup 6 0x4654446824f111f4d340a6888e92631a0419386651bee465488486b3111a19f435a893118ee27cc5da84e50b3a082c1918e41189e05443649301066243045fb46c993e609bc332870323d60ac40e786c917ed2ab62d9858523ea491c92a8aac9bef029c13786b50e0644446fb92e7007a042c704815b07164c0497f8e0d227138262d9801b01264c649238aad838a401a498d109028a0c9c332829b0d6a1c0c359824f0d024654556888f269a0544980855304b624c42c192570fae382408f81831d352ab634083270cca4654884826f05361ad438186b3155a054498089311bee47ac1588e7303fa0984039855b1cff378c0c18e7ea3d709bc02782a3023e1f5c2bd858f24aa4bdc983519184264bda556c145049e4d34447d191111e2ab28a6c57b0b1e08ca447cba92642496c4474aad935a3cac4f3488f8b7a12b42ee853517d10c9e44682f10d6a1acc447877d064e2a66053816b09b2064437b8261038a491a193c3271559223e8848df7057a261c55e80ab1bae0bf46fd488d8d6a1acc4464327a2c21414888935f06160c9c3e88273259d22365af899b0b7a223c4468b63049e1a0454c8665266649245908b530b560c6497f84ad16792a6654c8b62861b13b42d69161061a4d7a57ac14d18a52ab615e8af515b2053474286350cfa0ffc55684831e5634ac57687870f0a099c329847f0e4e15bc3d650e9807e00ec115482582b603cc0b740078482001c4124e41895a2fda6f9c3ff029a120c1bf92c91fbd339e36c91eb0a11209635986b51d7220945dc895712aa2d8c64590f50b324bcc6f98c53229a31ea412ceb90d663904916921119ce209c41289ad25e6275c0a690e8a4233ae435a86b3129e25345da92f31be6313c63b859d229b0c8c8a64eb9814e41ec908816a99cf16f4720922d0d6637cc67384770af6163c92a92f3116a4d144994df38d0213b42d6864722c214140e5837104564a8c89f80a5243e02bc1788df303023ae2673c5bd04161acc35a8ba9269a0ffc8c8814d19ce12b41bf8b74a45b1ad4359934913e6209c41292f313ae0534874922d135943a62cc8f2b09060dfc4f38d2b22c2072c3c1831921d14d2635a86b304a6253c4a692f3189e4d249168bb4a693053410584831a561e1c23f82fb1fbd4bce23b9307037e47c28a6c67d09060dfc0a693491a5606bc3c190e984561d6c8a64e418d6a1acc446888f16be266c87485bd1c8248b605392f320f6484626c86f69c83223c44686811c8213b432391610396484410b8213245a2a6615e8a98800f090400353339c8246568b0850509d60c3c8f540078d661ad40038b63191627d410585bd2329483e399871d22ce2fea8cac6b312aa255c907930704e64652907c6b316c619f435a8c8b028a314c9ad935917722ea463d848306fe139473d4e41a6a22c3a003c0072602051435986b52666483c2de825326c64d7410582bd1c820b4c9aa873303961e2c5d489310bb94d8e053838b25fe08ac89c81cb26c30f8c197535fa2c214148f5c3710655390698082fd26aa390401f81bf05e21a8428e826f009e01441584ba98b3216545d449318a5614d4298893312622bb4639851d0cca173c8f5535d911a223c5879307042648449a8d34516a5483e9808155104e20949075333a60205544a7894d241f147494a9195837e47c4115847302c2186c14b50e996be094c4cd4007a6a21acc87481450d6a4d6c9ac934d26aa00fc0d79195000e46440ad920f004e006c0508593240146568ca848326654d6e83d858f042e4d5c085815aa6b34584282921106e2085c19593318056056a8cad331266634ac795878716be27cc23f9194a6a31acc87481450d6a4d44103858f042e056c07c80ff01e645ec9ab934d07fe0bec17e919126aa480c72081af0c2a0bc490782b10aba158c0e7846f0f061c7412289f30b3226b29abd13909b21ce28bdc64722f54d4635a86b324220bec17e9355035e41ec9a690e9028a464490785930462057c772519189064d448c8535584564d4e0b0828ea32318d42418b0f175226b45da85bd0a6a16ac2ee84110f6e1ed43bd872f232219d29a8cba90b2a2ed29a7c2ff1df54d366208c4f13ae2e4c9a5c5bd04a64d1619185aaa41f18d49a29349175226b49078bb4a6930dfc69592230f061e1c5a98c7713ce11fc2de820b2306183c3cb5345a662488c999c9ad04a62ed2998cc7704a6279a990cd2b207b12b45ba50158b4a40527f3c2df1fce445a120c2410d6a1adc4af895d22b63d0e62b8edf895a2ffa73dd03d1a5539e6241828f052606bc323932085db06fc119424184821acc176933105de3b7c15e90f49bb337640c18e789ceb39ec0c18dde9bab37540c18e749dbf2bd412989869be32a04129897285db1acc99886a305de4d140a7815705da1c0c884811d1be24bec6fb907f1ce63a1c2418ed79bc2060c73e4e8797722ab615e8aac9ce70bf46ddc17902f636ea6fbc19102ba09840e2828e9be34cc417793468e73029c0b742ed85b2055c0a782ef0d42085435982c920fa4d1c14092111be23d0c17687390dd241fc73984d70322063c0ae9107023a0a4c30d843f2666120c6fb81831d0d39ce76f8e2902c20434772822b023a120c87c8e73155a0a7476b4edf8502041409882930212186c0728e7308c240d421d8ee30872105476f53478d66)) (q (ReplayFast.packedGroup 6 0x1c1208e9b1e760afc5094f3b8c76165c24286890fc61e2c15f859712c6094c2de85df079a285274dc21525960af415f82cb895a27fa120c63b0b2e121434487e30f3209040a29119059626248608993150a0af44bb42cb828a446431d8597090a1a243f1878b261a469412985bd0a56177c2828b07079a2c62120c63b0b2e121434487db20f21f8c3c583ff144a11bc2b885690482262498691a512e62c1a120c7e30d0208548a292cb0d421a8c1868241057a25e2120c78b0e3a4c348d28253048a14ac29881cf0a462e8a003c0070596090435b8c908a130e2c2d980a725fe44e41f483e322824c1c980832f0c36084c0e0822f0a12081413047ad87c64c041974241800e0b2c3d68c8d04823a6c64842418482001c1658b650f5a2eec79d89f7150e16642de92850e661e2c2ef83cd17f93cee00382cb04a627da780cffd22fd39e6512873705a137ce1e691dc94ef18fc2cc8f3d02291756191863f09ca0dfc24185990f321d6c3cb81150baa0e8a3d6d15d000e1ae2165c2cb0f5a16bc0038a770566464253ec20b05a51eb616580070d720f9c89c8bff07161dce2568c568e4f029c37b907a8733082c6f942cb800e29dc165915d23210b2e0038a772322001c35c8f53177a44241208a7714fa19f431a89f904160b2c39385e70be217d42828c7f09ca0c8c2ce87731912170c29784f91f163e0c1cc87928ee719a4290830b05ee3d9a393c2f71e750b2e120800714ee29f44fc820b0d722ef4884895f12ba18d478085f10bea141463f83230b3a0b2c62b877309f21e6439387d50c1a1f0433a8c2d088e100c810930708e613740df815f22991c9e31a84f90f263ff439387c1209e30b23b9c6b912be25742978c890cd24842393c4e50cfa18d43ea87cf0f9a1e6439784f905ae19bc0a2872520420ff461642cb8b3a0c8c137863507fe120c39382cb144a39e43c081050ede107a393c48307fe0c8c272867d0c6a1eb4339866f08321dcc3935211a17e483e0ee93069e0309040038a7714fa1ae4884826f222231fc17e8f009ea7001c53b8f5323230afc8c851eb8b4e4a941f59307065607042854f53a2ba3d4a8cfc4030c593d4e0038f5313f1463e241919e9ea7001c35c824f048229dc53e820b231e3d4c6f98bbca31f001c127918f04de1ae48888c7f048229dc53e82ff1e033c047a9cf5318ad413e82790209e032ef42ce83230c6a120c78087ad09f20b2c3c9907914491eb610586350646167427c87931ffa1eb2780cbbd0a56141463f83230a5e32242e58669254a148426c830b1e01464654486b71505463e8ae9109800e43fe15e8afc9ea7257c4ae931294fb2d9c35b8b6094ef29f40038f5314ed432613d802e8f8318d43e04f538ba61ae474dc5af1e7e029c8648f530e0646fc8a686f726ae0edc1b683e9021e49ec9494a779d3629f400385d30d720afc4ba8a390b7a4d1479f8a76a1eb05cc1814e9b800e174c35c8e9b049e29f4864c5af1e7e029c83d822b0b1e084c1db935724f607325dcc5bb17714306191920c9d37001c2e98e9b0d7140de0a290209d37094c4d78f3f13d22bd44e04e7b865e0ec23b6c6d906321db21ccc3990d9538262d782b29bef0c64082841e9be30bec1808ef08edb18d428482950a5604143b647c18ca21f023b6c76d083934ae18c83c9075d322e31a8323241a43fc20f4bb9879a176a57ac5bb0a6a165419183cd241a1e563ca85da955b0afc513479b86321edc1db874b231e45323aec59507fe18d41bf83231e5648340a2879b0eba1dcc1d4841f013204140b64a8584de444253ec0070ba6457435c46fb8df6289253ac0a7111a2ab24b9c52b0a09212613991908e3f0ffc2de820b0cfa1664512888f0c12183c37d47198b9e198429143278896106a003c241000e1ad4359832716c62a145fd89f521ea082c94290c922cd1bee33e87810f0e42b423f856f05ad0c9e19386b50d664d1c53a87030df605140a682bf0cca21244238a61204211d49838a7d0c56102c0ee811f05611bee15f824f0cca2124423897304162bd45309307005209e452480ab22ce1c6438f872f0df60b4c17e92d9030a07f408882b0976b0dbc1954a758d6a1acc5da82bf1502212442389731be216f4983821320f628dc9a28a750b5a07041164bb58d660afc57a934095f312b44df825317ed2bd62568a48944b120c69543278d660afc5124007800e090419349f3a49246524abc5b3014e40ec92a816b02da072c0df84d9021644e41d8838920c22536032832e911b063c08687388d930e0c23743278d66223412786b50d020c9c4ab8955191627d42de820b129a2a645dc85990d921994137919518f613944f98c53260e11d40df861b052127ce33e814d111d1b2617886c90efa2bd24a6c6b313ea082c33e824f028a1b246fb8665028a1ad43598c8b13ea16f44aa89570d022ee42cc919518f613944478c5312634c1c97781bf26a64532447c48306fe39ea364c9f504162be49079036864f1a0419386650d6a24c454c91950d66223433e888f13e62ed463b820b09ca16747208c4f0efa25344a7930700521b22447c681064e199435a893115324654359888d049e38243be888e9c1324c4193826f0cca1ad43818e0908ee11d42bd858f0c36102c92a829123d606fc1588051260d38263598681064e199435a89311532) (ReplayFast.packedGroup 6 0x2cec2568b1e81db03b43ee82ef01da052c42f886122b5052e07682b502ae446483940ed81da052c9148ad7095a2aea0a5d145056a297c8a2904081db08542cb863b0d421a8c17780ed15ae261424282530d121f6c83c814b22320b84506862904fe0bac39e8187068a1c0c08e810f1ce6059411390bc82970ffc430885f028a054c0a78a2508de415c0a58aaa81db165c31d82b505720aec07689d512e2121488c8689028a1f6c83c8a2525f626aa076c25301d9067e0a2911881db16f42cb863b033e1a2482987e30fc21f6c29587990e3a11ec3c590790bbe0d840cf85bd05de08542cb86810c7619dc0e3911905c2297c20082630c520ffc2c8865d06f229ec237818101d9071e10a814f048e41f497d903b237e071c96c4247828a091c52f8a251469091e0a28505048e241c4818b91187e0f5c19192d50daa13f46238707035e148c0d89355032a408a123ca25095a2dca0cfc48f090a2e4497d8a5e82970de48254009800e165c00482bf0296067c12387e3215e0bec18d838688db0694158438790f20b2c2d980a70a6a263c2de930d0b561edc18c874b076e41940d7914c848f091c18dd1410c560fec30d93010b660e2c97f9139063601041f1865108961424197882f03961db2123c78b1432263c98691a512e62cd20cfc14b057a0afc0cf4211834a0782104c5b70a62193c28b419f833e1f8c1088246833f09043c5838682970af415f814b0b2e18ec104819f0fc61a2424790d910d62a2c509930725de21240df81d9229a40fc8f8419f8d021e640cf89770cca26244b190c11d35067e3c5871d04a616f498691a50a5614c40cf80ed015610de50a8505163108262cb86810c762c0c50c8a8f091e199434491950fc62cd43cc90c082970af415f8597042a052c3f187e10f3211ec3c5877b086e11b43ee85970d421a8c177820904a616f498691a50bbe15a429585230a4243e418581d70ad90826177820912c243041389111130115b655283cd156d15a65048ae70acf09c4888446d8c7616dc298864f0a2a469433a87c1066a111c236914512ca13a6331923688db1a84177923712f910de2cb82bd042a052c3f1878b057e0e1e21b846d05de0e1c501930d04e24444568446da28a096c52d44378a6246941c3c96712fe0e16177914486374b7443a88730a110b2e43b8a1924922cd2123c21504964b2c42b8a0314ea4bea120c1572485084610a85b30d020e2c8a092f50c561a8c16d420992f20bbc12d89a683af16b428541b784ee0bbc8a841a3879213720d0ca030a0a2b420a5c63b0d12123c9658aa110a2214c8ad414782ae4d0a056c9670a0a273a007c3011df5002615e8241000e0b2c25d80ad04120b0c15f863b07fe165c24286890fb61f8c3c587e10ede1e6433b87fd0012003c2ee85670b7628540a586710e4a098c0779111132641940a3819b0dfa1bfa0a5c63b0832106c18c810522c20a3c0d790651325003e31d83ff0b2e121434487db0fc61e2c3f087fd058a0b0c15f876f030a0e5433b85350a7e19cc33784190836039c00785970296177c2dd898a82970f444c5400f80b61b5439d82470649002616282c3057e18ec1ff8597090a1a243ed87e308f61e2c3f0870f072a1dbc12c80090c76165c24286890fc21dec1ff876f030a1f8c3c5800f08a619d420c841b0c1a0d64190831b01ce176c2b5814b02121b94375870b00221c140eb81b70345003e236863b0b2e121434487e107fe1dbc0c287e30f321f6c33b86cd00b61b4c36a87550e761bac38383850ce2003c2dd8147034213a4192826d083d068639286cb01de068437e41478cee13948328725033606c2007c63b0b2e121434487e10ede1f8c3c587990fb60ffc33b83db0bb6051c2b381090e4a107c37e800f033608421c2c63b0b2e121434487e10ede0ffc20d826d81ce0422108d0650649002631d848507fe06142cb86770a6a14fc33985d70d9a016c20c873b064a13a4004800f070a08443654209858a0b0c15f863b07fe165c24286890fb61f8c23d878b0fc21c3c3b781850e3a19dc98691a504a616f4295853f0ce619bc2ef841b01ce067c330852b0b9e148c0e785bd01da011405f82090daa091e274800f0dae1c920cfcb4d0a0a287a0c2c0350072107a076c5cf0cc2467429140ad872a18ec2cb84850d121f6c83c87e10ede1f8c3c583ff08de15a41c182c3058a02b4337867120a6176c20c825906b20f6c4378766815b12141ff83950c76165c34487db20f211bc2b885690ada0e141c1819f058a10dc1c383790df21f843bd87e30f1619dc39286010f82414c2ed867504b20c0422983db0ece1d8c37986e3015a06140768116833f0afc31d85970d121f843b787e30f161c743ed8677261a4694129853f0ce619bc2ef841908361c9419280e90e521d1c1368765033e0f6c05f824690df00e443786d08c0314d479d42cb857a18040a29119057e0b7416549b9895a25ea387c67709ce16dc298864f0a2e4694392819f057e0b0c07781d30e1e09b2300c2410b660af41ca80070c76165c24286890fb641e43f0876f0fc61e2c1ff846f06f215a41c28383086e18048d282530ce6177c6958418886f165c34487e10ef61f8c3c5847b0a62193c28a90530bb619d412c84368c0326e4300901709de260a79dc98b1372412c82384ef13c13a6e8ca89928483)))) (q (q (q (ReplayFast.packedGroup 6 0x1e143f2914922222eaa15cc2b916ed2036003863b00021ad43b6859f0d121f8c3ad87990ffa203459f890d121e09bc2d382152222310c8be90fd035e0de497585e723fd203600380010d6a1db4364863b1013167c34487db20f2067c51247fd80021ad498b80010d6a1e245b282bd15351ee62568b768f13000435a80088efb40c48a4476d891e12145ca4763876a4d841db474785ce19dc133865f0abe1cc434547018e02161c316473d86c610c239dc2e703411c0613987008e534a5431647278ade183c1674725837e00ba192c4f706491c4e24292088e1f09c4170470b86c21b4237cc39526024d7c1988b5506463e4a379c32323b91b262568b228a13051415c44018262106a000c0070d0e000435c400985f24512000c0070012000420082e70c76142434687e30fb63ff40e38c4d13e20b9c33b820b14fa0b3c0a2860f24862ecc2cf847706f21e5c2e48bf48a13252c4a4848f090a2ecc2848c4c8ce30dec3cb44018972100440f881d13a60b9c28489a9091e3f843ed8ffd0ce2051481089c7096626ea338c81f103a0b444b789311d79175e191917288030b9c105863b0bae1a343ed8ffd059e09ac13482630c1e184453e8145250a1f843b787e3097203b43ad87990cca1a0433b8401248619c498084770b3e15ec1bc858f0f2e1724522935f21fa2f92200c63b0ad210042cd800d822a0c8c29e8419083e13f422a800c8baf123c10584b905ce175c3ed8ffd250a29f4167814504c619c6200930108ea490c23b861b081622bc4568a33072200bc337c1bf052110065c7840114b9175e24784b901da1994173868121ae0afc2eb4601815609322ebc5692602175c1c5913925fe0fa4020850900c6210413093628baf22bc4568a3313e62e922b4c8ff120229744f98c3c89730b9c31d840f890a06860d0868c88032a6475c40ad8b921e5a000c00700120004056424585ce165c34587e70e7e1f6c7fe82450fc50d561de8514815b02b4200863b05ce165c34587e70e7e1f6c7fe87e3048a208441189d5260214244d5848f06aa051481089c9096626f21aac9ab10462084332868105a225c44f989e506623fb2122c71d070d02b631d82e70b2e1a2c3f1871d0f161f6c7fe87e70e7e02b42008245130a100431d82e70b2e1a2c3f1871d0f161f6c7fe87e70e7e02b47f5814504ce275423a902107f6272432f87b8848b123c122885f10c22b5c2848aaa848b18ec17385970d161f6c7fe82671fd640e4103856f028a123c31d85970d161f8433b8355215a197c122924320422e0a1aac3fb08ea09165c88957056a297a0d0c1c70fb502b62cb82e70416094c96b85bd2372469412290390606177c02280bb03e2217409a82c706c240a2000c009034202b41aa80070c760b9c2cb868b0fb6071c3f1871d1ffa1f9c39f83870976096c20780010ad10d56003863b05ce165c34587e30f32430424787db038e1c747fe87e70e7e0e1c33284bb0d02096c00089e113a2206440d89f30efa25b40a282d0838f3ff483c82e7038d02b600386810012068433284010d4618ec17385970d161f9c39f87db1ffa1f843bd87e30e3a1e64343838706aa1b5c05685d709721f0430092dd101214222ebc4b90bad02b633286d70d020e5486080ad0ce214ac3e0866f0d924c1a36bc05100a614a2364c06b007e00ec0338815101209842d687d70b1e08ba338c21304f20774981884903820afc4b5466f902220344e789f30cbb0afc4b340ad8cca148c290805103ba0c2c0569307007e075c40a460189de200440189a1260e100c109827903ba4c0c3168849038219222ebc7e30e3a1f6c7fe87e70e7e0e1c3c589a3136616ec2b6c5dd0bb6093c1e4872689731f8c38e87db1ffa1f9c39f83870cca14ac29a852300a20774056930700824bfc40040ad857e02b21aac009000e0b9c31d85970d161f8c38e87db1ffa1f9c39f83870d020684332840109761e64207800113a2206440d8509134e43044f089f3057e25b2000c2e70c76165c34587e30fc21dec3c5847b0b6e14c4327851520a6176c3e0867505860b1412c83bd06aa00043c484b8881f0b9c31d85970d161f8c38e87db1ffa1f9c39f838709761f8415e878b08f619dc247840f0ad3274440c881b0a12269a207c77b09ce16dc298864f041214542ee85db0cea0b0c12c840f215a09a40e987130eaa4a3a1c3c2530b7a29f487a91b8834315a40038009070e18ec17385970d161f8c3c587db1ffa0af40d087e10ef6096c2eb85830ada1f5c4bf45d78c760b9c2cb868b0fc21dec3f1878b0fb63ff415e81a104b61abc331856c83430b9c53e81a1028a1df21c3c0070c760e1c004456d930625f429887c08ad3002416482f08343165c96b91a5261a14ac0d044018c760e1e1738597068b1a2c3ed8ffd20f2071e2429004801300240e38b5d129625248ad831b989a091e2568bf4838f002400381c7048e221444386810c7614249838b0b091e167c34487e30f320c6c3328345057e28821a2c885110e27cc4248b4f03ba04542978b5686370af454a4247967212b458e41c78012071c12342bb94ba12b452242b987fe1b22123d22901d9071e00482ef01db0af43e94009800e002407689990b7a094c0e3888b1112165c31d82470d121f8c3c585df0a122c341e68b1e848f222c444848f0a122c320e3c0ed0297) (ReplayFast.packedGroup 6 0x2b6c3be8a248ae713347ac44f583163bb2006c0010d82003427a887b0b5e0acc15f857290f716bc159879b857e299a2b9ca5d0926291227ac6c10a3e13d2080c1012532056a27ac6c10b5e0acc2b984f5092e22ba27ac6c110f615cc3cd8497057e16bc159859509ca19f427a890312cd1e6e2d782b30f360afc4494917a29a0eda449c1b714391e6e15f86350b5e0acc053879b036e258a3cdc5950a6a094c2de88570f3616aa2b9c6c10b5e0acc43c86c10b5e0acc2b982bf14c915ce360887b0ae60afc33d85af0566224a483c4ad147d224e2ca853509ca25a444989038416094c2de87b50b563f8c18c8379014e0eda2b9c5af05660afc33d8a1b14ca4b2c272859512d2081c12985bd0ae628fa457c2bf14b121ee36088af092e16bc159887a89eb29644b3853509e922be2d782b310d5224e4b48a6509eb165442b400d800213d40068b9b092e2e3a006c6c11e7e0034360865d092e0af45508893112f0afc51648939716165429a86350c8a09bc44b87b71125225e3a592169127215c4d1488b84de4cea439c5cf0a41215e1298d268ee306bc08282968cbb2e2432e8771150a1efe15f8a2e8ee32e5c4d285950a6a139433e820b04a616f42ee87b51fc60e0c5b6465d857a2a8a27ac0010cba13d22b4c36f066513d63df84970d821a0442b86650ee213d415f85688ee330f493183230b3a12242288635057e2974322826f243e0fec20c87710f3248548be4857857a2b523dfc00d0d8230cc3dec7bf0896304c3de814d24c616c41bf8483122e246473c8a2514ce1e0c3228a85243e1e643ad8c5b080a101c84190fc8f7f1ef40a6848307fe18d473c8a2514ce1e04542876f18b60c8c20c47bd8c6a1bec56f478d8f6a1ecc3df872f0e2e1cfc1c3471f829a1c7a32ec00110e61144244849711160ae43c68a850cba0f5424484510b321ef4417478d87aa224c3c68856912716643c589cf105f094c41742b98912114431a90c10a6a0ae43cc860b0faa19d2445c4970d82457443dc2bf057a280a43bc2bd15a121ce0008873000e21dc6178a8510f30afc52b487795ea2f32439c0010d8200344398875150a18d40a68e790e3e25a243ac635029a3cac38f89da90e7457443546fb84ce194c0a683ff0df521be0a68a248f7b1ef43638856905f16f42ef4819808200fc28741c38386339a3aec66308750ae631a8872801b0034437882f0eba1994006886f0d020ae48ca82bf092e286215cc75d0d82003443782b924c6206415f8497166a2864322826f243e0a4c1fd8105191521ce1919101218121be340887b10fe2c1440a8665108227cc42e430d842a1a048a286a3061921ae15f8c6290bb0afc50d485783161342420cb4516824d2c4c8475d801a1b048ae875c905f125c5814819892e2ce240ac2bd15211d7615f82bd13f50ae615c848909062cca15ccb0508fa2c0a006c6c1042a4b2c8ae8f3f001a0af415c82bf13f90ae63e982bf140e1d74501400d801a0af4551847d154100362448483000f0af456740018002003440882b900021ad40038bbb102a2d94173863b0b3e123c34487db1ffa1f8c33b89f704161c9c40c8bfc902b000415c86b5001a25644ad915a8573003400082b910230f9c8ac432787fa0c9a15cc00d1022001c15c80010d6a408417386770b4e0af440a87e30fc21f6c3bd8ffd105e22dc45c89af26562e1c5bb8aaf041609bc88887c10b921c9c5d5852f0b362ec43cb85cb06f21eea417c2e7091e0b2417b8f6c903317243384815857a3f8486b932b155e2a145d54811828a001c15c82e70592000435a82f7057a20442478f6c90230b9c4d7932b155e29f4137847f22221f9c86b8baa8df31f843b7841885730034000800705724c042f283e70bde17d41e486b50c76051c4088893112e2c8c247859f06f647ac3448b550fc60c8c3ad83a2857300348ac800d00021ad415c82bf0df1204658888b71172456a37cca27109621348ad42b9801a000435a800725b64514588848f0df1003600086b510224ca400680010d6a20441f3800705720b9c40c87db102a276240dc675082213e240cc90d121e435c9248c42902b0b9c7fe8a7d028a19b2408c00709720ae2406c11b080e040a336c0a70dee255a006c00705720b9c00086b50c761db434687db1ffa19b40068a63250a27623c4c11506464892006c00700021ad43368b9518aa0ae43b6859f0c760b9c34687db1ffa1f843b787e30f32276410582cf0c22098c134826b0502169c0e5800d188519b6003863b05720b9c00086b50eda06820e5c1cb0db237dc8bd446f8ede18ec33b84e5022a0c8c856866d08310ae623780010d6a0ae459f9329101a4462237c46f00021ad4364446f8572001c00086b50f1209dc408881507ce169431d84850d1a11bc88b481585d612b4525446f8fb641e43f0876f07fe121431d814508de0de41da83af02be0c6426e8447083120463c482770002445c406c14f21a60f9c10a80a722722ae498483b1071225323c4c0010d6a1e2498b47fd85f2454215cc0010d6a001c3b687fd101a20445888b950c7628e4175868d0fb641e413b9117028a0ae2408c80d00021ad499480010d6a20344088aad16c9204600380010d6a1db43fe800704ee18ec2cf86890fb641e49638a24901b1ff400380010d6a1db44068b11172a09bc88c81450572)) (q (ReplayFast.packedGroup 6 0xffc2418a250f021dbc0e58c61064616749118771083d19760e3894904821a5450d86150cba2c1442288408cbb191432e47bda4420ccc1b685f68cbb252443c8a1d12921a5432e88750f79287e0a68a250e6e253232ec2410cba2e6a50ec5a30d31286e0e38a0d8d2e2526358800c838f090425381c716961aec63782e71f19071e50681c710d50e664bc8a1b05d62d220e3c1c712f225245a441c78efa090425381c7173e30dc1cc89de838f18d40e3868c941b09042538a0d143e003450e4a1f8482129c0d08a1d85e23e8a506ca1f001a1a043328241141a465450e4a1f941a1a043328241232a068450ec4a705fa0bec78a8f630f4601dc08681430666284e7328fd1082a3eca506c241094e3e340d086c09413186c23949fd8b8a4122309c6790c2526be2e3904892471f6c7ee850c902b19a485f42418482248c4d784b510290906491824113e5248e704892293e3055c88b492393e226bc4da8241124a248c8ad8c19095230e24f9c2bf14d927c612086bb135e117417b8f9f0896305c59389c785ce3dba4dac4b51bd126be96e89ae8c2726d430990ad08fe1fbc91549b58ade47524d7c241134f269c4d4c4b7095e2f324d3cc39095a2f823d2d2c10f4925e617382e514d525c652b8a6d095628fa4b7ce0102f63bca483cf891eee1054728479b86de119a229c61b08890b8e21f843d080a0d1a146c1811c010906146886b08a60e2c146879b04820b8c2d784730c361a6a40ac2bf149d0b8e360881510ba055c171481592620b9c2cb90af0fc61f6c3f3871d1ffa1cfc15f838712d11e6e14682410f351eee19a8872851b114c3dd828d22362052481c15722d523ce298825320a5224e33186aa8f8f01cc3e347bb88a61eec164838b0fae0a34178845d1f3e0af42258ac2851b114c1c582410b66029c97f913900820db453991f307ee05bc83d822b00be042c2c4828d2402102490f47bb84823824360445388a60afc48146fd85de3e8a229c453057a224a229ce0908a61a74120800d25ca2ccc5a48241168a26442de82530c6a12148298531227a2d0a229c6fd08a61a74120800d20aa24c237ec45304820b9c37e81c7838e1f6a37ec6350d1a42bc24285971865114e704845305ce090431a840f05ce30cc5e688f3139a1f8c129820b2589090612086fd250624c21f2c3e5065d090648385cd0482420422e86fd0b4a0acc60b844b0b9a16941598921123e0e2c4ef8bdf01561eec88a8e1e92db1854842494d94fa0b444b446fd8482241c37e896d10d617348408681232e25324b6c6fd120e173412090810d02446c4a6c45d164e264458b844b0156359c70f914720291bf6483838b0fae117417382410b4a173437e894d12c3112c7c4494d85ce237c4e28bc101561eec88a8e00929719943544907848225344358241129625342d285cd0d4e1ab430a862305e24be448384ad09522f024abce0103063a4a4a6c6652109252e2e682412101241e47b830c91e723cc47b90d7249230ba120c6b10482241c498c2bf14d5114e2298c36920f241c120838b0fae246615f8a4f096628fa483c241120e21ac48c84ad1261252617581b7143524c60db8b16923306dc599490784820b9c31a81c70fb61a342428878838f3ff40e38a5723162732481c90714ad224e56784ad15691df63be8b32848309040d0838b0fae1ac443ecc1709662f7a120c1a104820e2c3eb889310fa0bc4173845d057a2b0c2258f6a91272c9c2598b1690fb0b9c137866503420e2c3eb85a50d021bf443e9243028a29f423f87e721ae223c259911117b5223e46f89f3181d21f64e284b313691dae0ab82ef22d51cee1fe87468dfb01b4020803b00ce49cc8d946018ede18d420d82c50211090e2978c648343169c14085cd0d6218d40d086fd139a23cc47b8c3711e223d4924830d185e2ccc2cd92e304160b9c3458acf0fc61f843ed87e70cca1e6438e877b1ffa1cfc167860d04d2090c295852f186242fc0e78bcd0b92180237ec6b10c6a1bf43b5873b08a51dae3b5877d895a2c5a3b5c5a70b9a4bf418684ad11891bf62428453895a2f7a186c271042a47fc81d81bf0e81068635886810c6a129c3b5844b034223cc47b8c37171230042cf86630d121f8c3cc82bd159e27cc6178673022906863b5845508a61ac425385a705021a0431a81a1053619940db9195061a1cec5cf8c5f06fe053451287830f321d6c87e820713be1674272867b111e17245ef430d87fe18d45a48b0510fa2d043be859f06461f8c3f087990eb61dbc237811522fa486c8c7841f033603a437e853d0e1906862538635061a21ec15e8ae303422a42186c4a706191dae35884a70d021dac47988f7186e2e2415e8acf0cca06dc4f98b33185e0b9c1918f870ad23dd23b5c3ff0d621a0431a8893030e240c33281b7232a1be43b582e70d1a1f843ed876f20f23ff420d810502d2051453e8a251349240e1ff8635061a21ec15e8ae315461a343f087db0ede41e420d8a25020a05140b4489387fe1ac43408635112619940db91950df21dac1738f87223a3bba3b5c3ff18be2e7c19184190ed641e443746f9960a2d043be83230df1224e2e686b1061a21ec7c38eef0286119c95c836906e644a47c592a520123cbc15e8adc90f70af457182e715211df65a4914916810c361389117061a051415e8ae31546) (ReplayFast.packedGroup 6 0x18d419187a4864f18d4193487b8b2e1a2242ec061021d2116272916522911efe020803b076d1ef61b383f08f7716e48a547a58a6a482c90647858c6a444a0f2c1ff03c91dfe27785511add17fe1e485fe8eeb099432687718b8e082c8e9476b880646c239ac8f10df51c9630a82b08df33ba40bd8dfa8d9717241bd86ca870705342428fdf0e6a11fc3c287e70df102b61c180ac8df31a3c2b187128d2b161411846698b4e08ba32ec62b04860e3c23c4601a6024c1423945d782aa0e4423c44eb8b4e08c2216c77f0d8a457c38943818b9a29fa182c2e90f4909a6132916522dd09063608a22838f2e7c5ef83cd18d105265068a2e800f05240a380068293052448c8149038e21720e5c48f2125071e0a4886b0cfa05240e381cb048225e41728a6d0c9a3cfc5328a3f09ca16742e2837b12d241241058fe48483071c0e5866b000e05241209263057e100c341896914da082c2e3864d20921fb439782cf04c618b451f86430f121674532424384f24322120c1c70396052431a82bf12d229ac34a8a6c8397052412087be838f19ac0a48241038e25e41728845145e25a453385bd04a61dc20e3c0070cd6052412081c7108a1efc79f9021028a25343998799057e29948608a66838f18d4120800702921efc0e382bf0cfa25a4535820b2126167c3ed8ffd129a1c9c0a2887506f245a451f41c78292123c4984149a2ba001c88d81c7029221ea0e3c149038e1aec17a8f6e838f05240e3824105e226a20e3c96102934574003911b02921aec12081c7138a072c22e8a850cba09a41918c1718de112c9768fb118d248842d387bd1fa6172c12141cb8482071c4e280070d0619ac20184eb0cba0c8c21181490d764b6c7ca830b066248841998f97004e0c147d28073069e0dbc1b6804b0a7a14bc0588f9f1f360cfc7058455017e1d341df88c30d99071e0a486bb000e1a0c1208635039611740e38f890896305c5bd88dd091e1a342cf906d0fc230443348381111d072e0a480070d06100c33584eb0c6a09040e586bb085a0c8c7bb922106660dbc392442d98c212dc5ed41cb97422e5c5cf8b050b36436c4d24149a2ba001c3b581cb0d0609043329195029221f4134c241138a18d4173848f164e0ff422586f882931994003876b03961a0c12091950c6a10b43ba887d091e424c0a487e1164e2d043b783fd0bad052610581cb000e1a0c1208665232a0a0431a848f2126167c3f087db0ede3ff453e82cf0c2209ac134818507022444607844b029218023bac9df091e276a216c241160a2dec4d28b97173e0ff4225865121ae1f843ed87750ef63ff43e08a7d0a5614bc21687bb1731271658282e7173d26a622e86351a6234d47b5844b182e2dec59389c51782123c849859f04160dec2e490668397001c0e5891fa10223c62c187d68e4b3e243398f8e8cbb2d041738c5e89d34884199836d0bf5072e003915d0cba1b042d382410d0619948ca876b1436072c4d4815502a2247c510840304de1f5c98083790b1e1c9492a887f09d223c4983491f88061994137848f0fae4c0448f89210b1e287c27488f1837e23c2510c99105ce277a392d15d0cfa082c1738c5f17be13942ce85c90e49072e12080070d0619948ca876b22ba286c31a81ca90f316741c0472587021c52274c4030cca09bc274843f10f2014c08d8724943f163c1c7839124aa00ba4edc63513be276c849859f07021f820e5c7d72042072c99a8145091e424c7ba87db06463ff45a08a7d13b5286e58289a5172e2e7c272820b0cfa0b9c86b859b0fc61f6c7fe82d3028a21d41bc80ad16d9283653383cd147d27ce331862c91eb0bc4449460191ea18024e6c4b716d926a6810800692c3198c4a4c2f10d2d23d63728419063a00420e1c81903851a5e35586970d5d23c62c79303035a0a8c222836921d921e6201866509d210fc029811b054606b40174875880611e2420c15705c220262c784788f8b19344d747898b8a0dec8eb47818b7a16aa3b8d3451e7e299237fc3cd17811bee33186ae8d2f1734360465d91261b042e6855287030c8c31a874b0ede45f408a81af0ce60a3c08284208397277c332868308061f5c2758bdf0722317c99a80ab016a0c8c6fe41c788ba258460c40079352001a006c6230d5d001e00689f3001a001c0e3894925ca21aa006c00d000e19140d0c65d0d2d003600386451419001e12084a7000e003435d8c6f14da0bac7c6400d838e06dc43540078482129c0e581c70c6a001c006880918dd003600381c70482129c0e5800d07fe09c431a82bd15c6167c34487e30fc21e643b7878922222b6a006c1c725ca06840064007838e30e40db8006839709045c484ad16d9071e0e58b33095e071a1bec50d21be43020e5c1c7039612bc00382bf14ae191447a88f10df619fc32686790c6a09bc9319111185e13942ce89cd0416171c82487f10fde4864297853d18621e643cb866922fa0e041be862d0f8a09ac13480110dfe06c237dc241057e28bc322869704820afc51786450d3a197635f85a30d35072e0e386350c9a072c257865c8d2b167c86d465d986e0b9c2cf91310b8a2f320e5c241095e2e220e3c1c70cba2d2c0e585b10d2619144f941cb987209045d0863503961bec57241cb987209045d081cb14da0b9450f41cb8d7e168c61c8241174218d4322826f029a))) (q (q (ReplayFast.packedGroup 6 0x173c32282e70d821a343f087db0fca1f9c3bd8ffd0d8e1cfc17384510916062c268830309420f2412789b704160b3c3068a4b25491bf624b843705921eac37e44378c8e10dc30e82f713e21f7a2ffca252062072a21bc647086e45145aa44378c8a30bc4e3856a881f220443b840f0bfe001c21b82cb85ee191c2b5864d135e1fb436281cb095e0b2c1738b350f5a2c1a165c56b0c5e1a341658f6e910315ac43b864d081e26bc3f686c5039618bc2ff80070c8e1eac2578c3b171623ec47c89312232085461e814f261110b6242842c90ef10dc323856b1102103c3228c2f0c3621dc441c2f71f4521de24784851756310c7fc82f710ee2faa440c4370c8e24dc49a915b0fbf310c2568bea8e1b29d418645ff886e1c34323862f0ad6103c32284bb0d76279c228848b0e5e31e42ff8b550f5630422ffc4510916193c17391cf0fc21f943f3877b0d8e1cfc3f5852b031613442ff83028e1b103c323856b086e279c2e1864f0c5e27a448184951102220c59a87df0e1a2c1a4f4c647092a1eac24f8bce93cf187463a864d0b8e12544818c3b13e22c22498c5c30c9e41243f686c50fe21e2c2cb85310d1623ce17d85dc884300d401c842090ef44548994437886e21dc34e8001182521de34e84370002001c228856b0916191436085cd081e21dc10582e7239e1f843ed87e50fce1dec7fe86c70e7e0b3c30687eb0a56062c26883030792093c95248778d3a10dc00086fd0f56001c323884189422c623d5c61d0c3621023c6d11f03951bf63238b35070a21da21bc6470c2a10dc0039085031a12845f244378ad6103c323862f0c2a27a421b848511e642144f344378c8e15ac207893113d2186c30a86fd091e10dc1739085169e14c43c691a4886f185432382810c3610dc2e987ab168510de2a88b4f04a614c47b28fa50f960bbc21b80ab1c452d3e5d2914118791bf62e184e70ad6191c317861511e62d3c37e8b42969f15ac323862f04160b9c34687e30b0230f45e786770ce22e2c5a4c0a70b662d225a1d085169d27a65f184ad0b0230ea498c64712620af457349318c2a15ac20786470c5e1a9c84285830aa224c424288f313cf12b45f248f38b8623ca498c6470c360af45748ab715a214c405584790f634454711440f8c8e1ec4003893113d2000432382bd130215ac31792e513260b9c2c0840f139d160630d86150b021a9a498c647096e26da481c2e720921c848e747b18c8e12844db472f8c9e165c298923a8ad7191c3228c7b0ad6001c2508be88ad7191c3228c7b0c2a15ac63f800117d2279c055913d210a31cc2a88c770a62094c71187cb1ec915ae3238645096e2fa2165c6470c361cbc48182cb0ad615742e28b1905ce42bc3ed8ffd141a0b4a397c4850596191c2e28bce85972cdc32286b91686123c242864d0c8e0a0482487ed0e5e1b1449888fb17160f9c8a282cb0cda05143d849319686193482487ed0d8a1cbc32386450c36240c4988a0d0f6124c649887ad910622043d64b438c8a191c8a28b53057a2bb432690490fe21c7432286470c3a185415681cf13ce082c12680ab17d116ae2ca85350b5527062dd85bd1381288e2e986b88b5717742d587b708221dec5114b378d3a0002594c5310a5a31ea58dc6b314cd2c264ca8b5916122c6c5a188dd166d2c6e2508b1a96132c6c25b8b5a8f5b456497f92490f5926564ca8b2909662c6a4cac99516124b7459bcc39166d26560e587e30f162c6c25b84a1168626542598b28932b2d6c54a8b57132a094c5454c618b4e428262fc08d02b5316e1f383b0987312b458d4c338b461a4a618c3231f6930be00086ba9827125c0034c11892e310a607d1571645287e2d28a1e98030dfc3cb477f89da1dfa192c35d06492f6e3419014979b18fc8d341cb8c76072a08ac63f02292ea62cb8ba8978309e498148dd8d6623725d9c68520bd2e6e3199218850718dc1414b99806e49fa5cbc52b0a5e148464448dd96da1a4c46e86150b061a9a5b6c5750af61a9c5a6c62108e52d2e1b983f090e719844394b4987ce0ed41d891f507124adc9204a1f87ce17f24bcc3e712f2136c0c78a1e964f0bc43554acf80ee2b3a538c5310a5e29c255ad0ed0fad206655a91488b5316a440c4add86462b72586c5450a152b962088e5a95bf01bc1f84ab58a5e2ad256ec3cb23b92b562448bbc959f01bc1f94ab98b2e44aa55ad11f0fd52ab68a4923925c12a66053822a952b1ad49134a9184160b3a547ce41189d2a2e2cc8f4494ff1afc5334a7b887a0d9c1714a6d8002299e2d8869894cb128c0034a5b8b461adc34c48f1880623c434d4a4f879217ea525c52b0fd519c62cf8670947f13942ce8768946b0c6427e4a338b060eda3b4c67d0b8e082c3cb47098ed21c22511c633246528861ea8a28943f118c2d283e706ee0dbc99b9240943716c48c34a0d828a11d24efc451000d27162e389c493b715ec2c185f8844b137c95684e0843b08741128590938b17144df49a981e64c924d2c5cb0a490d062a486670b960d04290497987ce13823bcc5c70ef1068e33a85db088e068a4b4c0a3071a0ed24b0c21524692536333843e92632c1c2478b528e1b0e2c97741c38b42191c0e1401180221c3248cd2bd22612446082828e91e3185421f48dd94121a4a42ec01d10b9230e2d385f8911f0b3c84b868e90fb) (ReplayFast.packedGroup 6 0x26bc29d853d006e201c06282c521751c6e38d895b06f2004432c82cb0b36186c8a084b70c9a13944cf89af0fe21da44b6c7ab15fd256e504871a8cb3256c16586590b3a1c6c30d8011096e19342728645164227144df90490fe21da41bc84728cb31c6c30d9141096e19624adc7ab0e35206e40d85be925f24d4553471b895e191438d84b717ad1c6e38d85c7096e26ca38dc0110946001c25b862f059624bc2cd864d209244c43f887ed05ce1e6436281cb0e36230445e86fd16d524de25789b2926b0c8c0e5912f22a524c62979120925f248c97690d691f74304479d0b9039523463c588f290ef14f40fa9064908b0af455e482389fe0ac240dd0df0f0920263cc81148e4f206c8a4471b960643ec59c470f96164b74595470982ae202438746f18c36185421d46598c8a2dd22b5c24f143d14e61738b08868b166c76a419f890a4522008c19f095e004420f819e8023067c00887ab061312dc58f419f80220c244ac895b16ca067c8ad8c54833f0c242568bfc80230c24165819f0b3618bc1738011089a0d1462a444d895e107e25b8bd48023067c17383090596166c008862f0c36185420f89f70cb241ac985898513da05147fc89ab0ad614ac85f81dd1042208c983441f833e0b2c17390d70fb63ff4184859b0cee1394317861b0416436c53e81451ff22eec3658bfc86130b2c0cf8309089a14e417390d70fb627747fe844d061214e4165819f083e30d4173859b0cee139430d820b14fa05147fc8b9d0d962f7229cc41f0a72185e2508bd48a7311340cf82e70596435c3f3873f03160c0c127848b0fb63ff43f1875b0022173431786190c2e14e4378814514fa0b4c1038bdb0b4e16442ef89aa8de30b9c86b87e70e7e062c181824f09161f8c3ad85cd208a21d41c385df86f215ec2cd83230ad60e8c2958a4e8a7311340cf82e70596435c245849d0fc61d6c3ed859b0c3614e40a28ff917062b745e345399ffa29f44e4444d889a2c7c20f911b17a9113620f83090c3a128461a89f1168d107e2568309092e2f72184c0110c2a092635a9084833f1914008819f19220c2435a824918d50c263228011033e25b464842558e4e314a124c4a117f5066e1ff83230906107a0ccc0e5024e1bc2074c7050e55004600882490e122f52008c61b228206642518709059623ec2cd81990c5e0044211871b10ee2dcc3f187e10fb60c8c3cc878b0ede3f7427c85390a6e123c46888cd0b7241243058419083e04cc4de8431010709541eb85de80231c245fa8709125e2f1c16588fb03961f8c3cc8bcd006e045429b85390fb61f843b78323091e06642dc87090b3619e4272862f0c36195c1fe9153108a107c2268425033603a4239875b06f21e5c1d183a9061223440418010925f066425a8b8291f706640cfc645033d23e62248c2890ef0b2c3228bfb11a6233c86b915b05ce2c7a38dcbf50e1312dc0cc4249895e06620cfc4b717f5066616586450c36067c0cc87090b3609245fa914117aa121434691490fc61e2c4de85bd211244f45f745098a124462124c71b11f2092438d8b5d10ee066238dc2490332186c38d9141095a2cea43bc61b22ad1c6e0cf819910ee094c05582cb0c8a186c30a868d095a1aac89e82ef11f624bc296871a925f450462348fba2822b5a124c1990c3609248a088f9895a3132124c709059616ec47c80ab04160b9c12990d720ee092247cc19910ef186c256914113a91c2632287088eb3186c8a04727895a2fea0ccc64503321c260cf8bfb095a314c2508c6b0966000448f8c288bab1f1c21bc0df07e506661238198870f12845b941998332067c1c3848f0b022e421c3c19f070e0664165859b086e2f545c883cd064647743ac874b022a14b489e8c46886f16040cf43878332067c6268581048f19143464199833e091c24282cb22921f8c3cc84ad050218bc2548497070e06640008b9c83331f843b787e30f3212141ff8677064617545e68115083e10640cc85390a6e04cc0d8870908ad0e1e89e8b7317de14b408a419f8c8a32441c38b65086e31543938bbb033e17fa393c38716ca10dc62a849718da256c4ac86fc886f0e1c5b2861b22ae0b2c5dd83230c8a32442478c8d0b2a072c3f1875b086d15ae247811521721a3a1c3c6451922323416582e721ae1f8c3ed87e70e3a3ff439f838713ed10de6f98bfc815b19dc2728485015a1f8c8a4435586aa176a165c4370fb60b2c32388f910ee2bac2b5861b18fa0e145a889e505ce3ff41058a7d0e4e051447d8fdf187d23ee33b8ff9174e167c3658be6886f0b2c32388f918fa21dc575856b086e0b9c1c28b5091f3191c1658881896e2f9a43bc2cb0c8e21dc495892f17ce12b48ad8c3e90ef191c165856b16a20b9c21b87db1ffa43344f2468d80021b0221bc647059615ac317861b03961a345d38485228230fa207c2e714fa425c85742cb886e299416587db1fba10dc3268647209217144d789b6859715ac21b81cb081e191c30a82cb0e1a12dc5b7470da2b24bfc44683e307d2010421c832f004229d403d852903fe1482165c70d086e12bc32389cf086e1a74165470d8ad610dc0e586470c3a27c425788f911f62e2c37ec5b30e1910de20784370dfa210600387df800244f22adc36b0406156a3d6c5971da91bf637e8647108218bc323856b086e103c89e848b0976)) (q (ReplayFast.packedGroup 6 0x2f0a0d9c09b097619140d986c1112506ce04d85cd0df502ce04d82ef092e02cc250818b06720b2c00885210976026c322861b0c2a0dac35186c10366096c8a08afe8367122c00882cb068a1f8c3cc87e10ede1f9c39f818b08a21f9436385d30c5e166c22a84d108420b9c181824f019621dc16283a5100e06ca22ac3210a7613e21d2c2e700220b2c1a2848b0fc61d6c2cd862f0c36103c0a284790716177c3b4436ba10a44f40c68bec8673026c30a8339210a06345e943398022122c22882cb068a1f9436384d107921f9c39f87e10ef6166c25d809b0c8a18bc35186c113662c54173820b0606223c127860d22164a9212dc3450fc2122c43c40b38942026c3228615016642140c68bf68167125c05986450c362f5c8a08b74816712ec322809b0d46062c00882cb0c8e18bc30d8615064611bc295852f17e22f24439852308720a8c21f928d223a02cc6ec41f3a12e435a0f5c6510672170449840ef8b964492056c36b068d026e1d180ad0c8a3d0c07782cb0c8a0e941d180ad191e165404d80110c5e4b746168bff089619443e085bb0f4a1f5418c878b03e503be1658645074a0e8c0568c8f00222ef457a8bfe815b0b2c0f5819f21ae00442cd8ed5000e45241d1864501de1db4487890d05ce1bf405640ef8596026c0cd81eb21ae45241d1861b04b61964077425b8c360b2c0f580110b363b5400383a50136066c0cf90d704b60e8c323861525ba0b9c607915716621c343d78994866b094c2d5425b8746186c5db8c5122ae0b9c5b041eb874a026c00887e10ef61f040f5825b0a1207ac165859b01361f8c3c5856c83e7176c1e485b3066900de2cd85dd0bb6032c83281f309f20c8401b819b0da21d9c1ed84510a2d100622a84008a2f166c2ee85db019641940f984f9064200dc0cd8d1f0da21b5437587670e0e0f6c24581b10836002c08445098746270212dc3a3184e4b7437941eb8596166c04d862f0fc61e6427c832120ca1f843bd878b08f6066c1d283a300220a045db825b1762193c2db90590cea17742ed81eb08aa032c5cc43a581360b2c284819b059614242cd83a501360e8c008862f04b62ec432785170f261f343ed87268a43193c24588188a2f00441d183a504b62ec4327852101361e4445c88b7260e2ddc2e08517039e2122290c509074a026c1d182cb0eda45243f18799022a1ee45ca4509874a026c1d182cb0c8a18745de81150f2641e4284852118ae2894437814505c22d9a290c61b0e120e9432283a30022026c1658bbd022a1e643ea87c1185a14842b4c647087215a43784521802218bc165809b074619141d28bbd08de001c000832305ee3e52284c64507460044165809b074a2ef408a87990faa1f04616858f0a121f5c62b45098c8a0e8c76f446f822a1e643ea845109121fac3059102874b18bc32282cb00220e8c04d8759074a191c6178b48877f0bdc15743a5800e0e944ef80070b363b5424587e30fc21e643b7877b20ca1fac0d7860b1222106a19ac38b075d066e479811481df0b9c58840ad96ce067c59f409b80220b2c29a83a301360cd40568bb7077e2fe204dc3a30c5e0a041658011066a1424056852104b6121c2cd83ff0646072c2ff87e30fc21e643ad876f08de486c8c7819b083203bc06280810266042437586df0135148629e852f0a760a045d8894512820c8c1ff84830b36072c2ff87e30fc21e643ad876f08de486c8c7819b083203bc062813321ed142616580110a5e0e8c2848bf3066a0b2c008852f074602b428483bf176114262848335015a096c1d183bf17b1142630a85cb0a561b5c85f8335015a096c1d18011077e235c15e920f157d02b616583350b360044297852b074619143ac85210eae02b462585cb0ebe001c2458ed50fca1b1c35d85a4815b1d5c1658335002214bc1d189ab0b962fcc4f784850b36067c05687db041641e42848b089357004429585210eae0cd424282cb033e1f9436389ab0b4b169492085f7000e277c1e484d093570e8c3228c2e8ebf000492047578596004429a83a30ead148629080110316001a290c2cb002214d41d185210eaf1d64379cc51095a2fe2290c6f30a56191c30a85cb07ce148421c909a8de71d6416580110a5e0e8c62584ad17e50e9662b849317fd0cd61d1864517fe0cd400884a1000d0cd632282cb00220e8c2978c890a6a323c2e580010a5626ac1d1864500220b2c29a8c8f07ce2ef45ff837b064616741e486150a5614bc64490bf0b9625744af85a70bf207f41f68335074a02640c7810d02dd0cd632283a313f217241bd861500220b2c37983350eae1d7c05583c69357169c4c2cc2f0bed1bce2978535191e32242e58b96877f191c165859b091e45243f1875b0de60e5419183a30c8a30bc7d9843906620ccc7e2802700e60efc0588e20908312845ec425b87461c6c12d8b110c8a2ef461782e705ee3dba38dc3a300221c6c420495b85ce0b4a38dc0110e360b2c2cd825b0c36125c2508b6b0ed3128457f899f141a103a38dc3a3002219143ef800709422dd232cc7090ed9096e88c825b0746196412d83a30f7119660ab8b9484b7096c2e783a30022185460983a980021a9a12dc01104b60bbc88d82bd15410e8e00886590596166c25184b70c9a256c1bc871b0646123c0e588fb0fc61f6c3cc875b1fba04545e683a90746) (ReplayFast.packedGroup 6 0xe94636928318ce0fbc1e68f7126020cc21d2c36b168e0e943c445098cae184a27cc383067230d45ee891f09663052252c36b168e082c4ad4345a5ae2772169c0a3076d07ce1a292ff063200449558c6b123624749248c5d0c720dac5a382e7094a246c48e924918ba4574635836b168e121461a92ff22b20db4197830f05ce3fe40a281f30b360b4c0d784fd0e961f8486b42d3814e0dac5a39247040e0b4a252c91b123a492462e859b00220dac5a3868f0fc61f6c3cc8ffd09fa06bc4ee90cd15c209bc148446f89de13b42ab4455839642e45e644218fd210843038ff08843412430187e88803165c34543c3a2ba29a21d2c20b13b90e8e008829287070cd4636436b923a246c8ad8345986a0ce62568bdc866b12dc5ee42cf811200ba165c683233d096e2e986be849b1844305860505ce091e95e891925be1a2a0f5c9df18da112461540b3894a42c204dc01125f100de2ad8528802300dc25481eb048e1d6400880370896194416586450c5e026c126859b126a2dc429785210cea001c3e780b30d8a0b9c345424d97e22dd4297920b0f09026e00880370896194404d82cb0c8a185438d887d126a2fdc124824c8167004401b844b0ca2026c16586450c5e1854124896d10fa24d405942478136091c008803707461f7c1264247802200dc123824d893a001a123c1eb0c8a2f445eb8011006e1944317844b059614bc33a87cf0d8a07ac2cd89350d1622f44608b6b05ce1bf458a42419c96105c7b941eb896600da059cc8103d62fda01bc011057a00440598007006e125c1204037813600dc05986150c8a1eac4a44241802202cc00380370337128455940ed8b9a0bc437d40b38136066c54a80370746191430a80b30d1a2c9a059c24101da0b2c8a487e30f16026c0cd8a95016600dc1d180110c8a186c346930d227a1f4c5568bed095a1c2462240ed8136066c54a80370022091c0768645002200dc04d819b227a191c54a85510c2a1a9c2c182cb0c3614d4126825b15ea0dac8a08e84849b0af42568abc848f026c0cd8a950746091a120c19b01362a5405980370746004416586470c8a1854120824d0d1a2a54353913d0aea16d42a88e410a6a11ac76582cf222a16ac711824f0476450c0f38f38859f193c3298af2849b090404d819b152a00dc1d180110c8a1a3448f8e848483066c04d8a950746191434684850136066c54a80b3006e004416586150d4e44f448f85b504820e0c19a87d28483193c3298ad28337004415e80370336185404d82410022421435a8007092e446c560419b8596066c008861509ca026c01b80b30b36090419c8007068a1f6c7fe87e10ef61f8c38e82bd151a082c2908ac70cee0b9c167860d0fd614ac85f81cf156217243cb83c304990ce617881b2848300dc0088241057a2b22120c2cb0022066c47d80b30b7a14d401b862f0c360af41298a9f20a612148a08ac0833719140088037048102ce04d861503364214059419b874600040cd80370672026c1658011000e0d143f1875b091614842cd861b0706260c4bd8add22821c6a1c1c2bd00210ce600880070942125c4d9419b806e0044322819a84830af4566419b857a261a059c09b074619143468581002202cc01b82bd12fd02ce00882bd137200de04d83a300220b2c32380b3000e09041778339006e00040cd83830ba614d420084ad074910061d180010b02026a1d2c98f05ce44f42a88f8e8707066c00880b3000e00dc04d8615095a09241d18001013616044e9419b806e12b41c18011067202cc00383a3000200dc165809b04820bbc3238615074a2a541d4913d0aea160c2a88401188a02ac297819b1c462e3c81789690169100654a859b10ea0514207870f132a14bc0cd43a58706004419c80b3000e0e8c00080370136090417782cb0b02172433b84e5164a301c10582e70b9a02ac86b87e30e3a19c48dc856b16f10e0e01b85c900220ce4165859b05360a04317853510ae094c3db87b320a616ac3a587170c9e13ec0fa90cf032e47848da4037802202cc003824101360bbc19c8037074618bc00089b11626082c17383830b022efa01bc09b074618bc30d8615152a0ea42c1803713762c7410582e7070611cc5e940378c2a0e8c04d83a90b6a000489e80110596166c140862f0c3614d447d8037074a215c12987b520a61b142d590d70c9e14e21d2c9b32282267a01bc53507fe12140cf90530fc61f8412987990f161dbc4038401006d0ce61d2809b04820bbc00880b3000e0e8c32286150002108425683392276308219cc3a30002026c00882cb0c8a2a5489e8c810a6a0ce2210cbf10b9e0ea21d2c09b002202cc00383a30596191c32285110c9e14bc00083a5095a2f244df8a950b8615445fb82530b563f521d2c0110166001c1d18001059614bc288809b04820bbc322861b0c2a096c19c8c0b228209245c28af518490ce604d86150746000416586470c8a186c54a83a90aa2160c19c836b2282313c4eb8b3d0b2a094c42b820b209a459a1b5cb93135a02ac3d8887486730b2c1ca83230ad23ed212dc09b0596191c322861b17922f5c54a91410ad215446188b748483004405980070746000430a86ab013506ce35a90c2816702cc0d9809b0c2a173435741b3897602cc0d9801101360b2c32283390a42090412d43398c8a12845e4425b8942))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e46a440e981d233f440c87cf19d6039c098886702121bac38281050526343427784f3125a46d468a40e98262037443b80e91a2a1ec4386813b058e064a43bcd2305f634da433c2871a6d1f3e08286290c321f3c433829524c9219e3e781050b1215dc14982308f9f1da40af8cfc8ed30bf469b472b8f9e19d2163c4d91a9d0a2e38d8d4a8363351c06580c51a46326c1118d3705163432074c0e9053621dc6a18015003a1ca417840e981d2223c45b8d4d0ce61da46a440e98e5634340cb81ef10ce0b1c07481b08e5707bc02482010446342c64d8281058e1cac6a7803301b609842f885f51a8e327406286d291731c846a242938c5218641498d0a90cf0a0468588671a1922de4478d4d0ce6352426b8d4e911f13b427792571a9d21de14d829d22c6336a433c2851a6d213665791b7193520661808d22900f02ec0638cac8fd314bc29682d681e703cc0b88173194902b62ee90510801026e056809b10ca219c2bb86190d362bf43948a9b05ce0bd469947b189de13cc0fe81e28ed3050c3d14653857a2a1a079ccd702fa329a046c03d09e613c404680f3005d07fe27784f303fe078a04dc09b1a66194c3b487b121a21ca23d8c0ad0f62194c42587288f6318a427786190f611da605682f48ca7013c02887e8813713b404d8653003a0184870884d021e332a329c09b24c6194c4ae8a8905ca1ca45b3465385d6194a04dc769105218a43b4858901360b8440382e71339201e30c85770d361da44fc409b8c3215dc04d869b13f11f7e8098cf4813718a404d82e723de26723d8c2910526402c21087e88ed302b427784f303ce1da41798d1303a21f7c69982e724c632223b4c629222e13bc27980ad03ce1ec405684ef0ed207444a191ee8fd3336414e8d108fbf2c240e8899c8f9b332466a47bf99fe1ece67a85131a0d1ec617c8d128f571eac66884171ac51eae20a841119a51e4e27784f1068d194e42582e70ca51e466878415198d1e2626984668ed3219c4a381d110511c063808d068ebf0ddc95c807508dd1d661bb8757840a11ba397c5770c321a4a056d26301591c6e64d839f1a8d1c3e1728b668ce30bac1738a268ca715fc2c386290aee289c42691fe815b02b43298c2f1981194e056871b0ca619c468385f11a1119c617e86708e130ddc23745f983fa1e9a056c4ef09e602b449685f88ce334f42f88d3e8bf3499c30f857f0b0e16243148577055a0bdc92a91fe8aaf4b3417b40ad8ca615fc2c386270aee02b42fe85570bf2135423990f1181917e6933861f0b1218a415682b10276064c033870f05ed02b6329861f0c521aec39785f9055a0ac438480ad0ce11c262c48629247e03e417082f68bf31aec32987090e5d155e2bf84ed0aee13bc2fe85f906ea07fc2ab472f8afe15dc2fc84d90bf51c9e26a92068e4313bc278843306911c6e29586530e361c842768c7d0a561c9c617924c8e4f13b439086530a561c3409e87270e5e097c84c472f8afe15dc1b989848e4f09743294721a4ce1c8427787270e5315fc2c386290aee47fa390c7210ca6187c314825d0f4e429a390c7210ca51c9e4a1852f12b11c86295871b8aee15fc61785f88e2f0db4813470fa3de0b82386c4ef09e624b48ec4701a4a233ca169c5870aee0b4a378c4f309e21c02329c6530de2498c35c470983fe1e9a056c4ef09e202b2378c77f09de1bc2380c51d211d1bc637885350a5a321a378c4ed09de4c6c63e46a38bb234b2345d26b19f20bec67b46718c3e189c26b843a8cb30bf4684465389da31e42778c8305ae14bc93186b90efd191e07c92688aab0ddc2aa464586e60fda309c66b05de1aaa2bec57d0b0a17e2308c37307da119a303c00703e5181678a84c71f9d180e78a8fd1099e3f3a2efc02d03ba0d1a2e4c4cd09963f2a2e1c2431ff5170630a861b0a2116d661983f28b57388475581771e29169670e83c51f79164e318872e8b031fb42b6c6c5039515ae33184030a21117e032806108bd15a62e786610dad156e030806508c5148627e85970b72143446887f089fb165c49190ae894b13f422184a48a23013c0298444894b129427e85110a2f12d425b8bc48a23055c4a889531fb513f62528b61096e2c72252c4a509fa2d142508b1c89fb129434e8b1d09662cac27cc001123d12960ab8443094a12cc47388e91fb5129646588c922b5108607891708787014c69043a58b1e15f43df42d797ea128416b43839eea393420a8f8686371c848c442d783e60b5c18d43818b8e10821b5c5b1042a46bc34d4345890e424a19ccbc10a02148a16bc2d7191a12dc5fa42d78d3a00045fa891f0966308a103c367069107ce19c8c350d06247448d820718d60e0c16b81f30b26166c2cb8c5d0702319a0f9c2d7068a07cc5344345840e31ac1b58345168d0b5e1038c6b06d62d1c5ce859f05ae0d1453442d7973a0b5c0a2820718d6072c4ee87db1ffa129219ac0110d06161c1c8872885af246c48e8339186a0e0c16b8c1509662f7216bc0110d06100c331870110e9081e1e183a5173a0dac5a3826505020ce461a84f922aa3cfc97f9159014e18bc7fb8c5d06320db40a2832f005a474410382d70e661e6427e8335035e31b4115928323e513e627c8f3f18ba165463386b107050e961d2859d1e7e31721d2c36b168e0b9419c8c351e7e3174191839517ba) (ReplayFast.packedGroup 6 0xc6c8244087896a12dc45d4059895e12dc46040558512393a005c0570006002c02a8cd702c6338420b8cc280ab002c02b80b70112058c02a8d01017e46dc653405580ae002c044816300aa058467280f309da088c001831902c60dd4380862902c216241708cf90aee186434d84ef0bf2021c32387bf02162c2453782e918e50156005808902c2015c0b18ce501d618a42c485770c321a6c682805500b2000c30f84ed09de33dc05e80cb194e34040438647021633fc183841101760a648f382b10fbe41ec3d98af315ce24bc28d40bb8aee162411640898016015c001808902be331420b8d048113002c02b86270c52040c04380bb0c4e18a408180c9001600ec2c3926308f2036405f80bd0182135407183750112065c0be8cf0832f000c18c84ef03fe129c169905700a61f3420b800281c705f467440d98006021c6518417196d03263d58002818305f467640bb81e63392043c03b09e613c40d8400b8176030c043800b1a4a000c2088d28801703641ba80870182002c06480570e1a1ec40cb80e309de340c68387bf0ce62bc2071d2630e1a0dd4060800b0da649340718aca832f1c343d887df032e1e8a060c61f0c4e030422041978e1a1ec41ba8077027e493c149800b032e07540018cdf082a330a0eac1d5000613b43c8841513be335492984f71839075614e8d16832f000c27684ef0f22065c8e181d51ac9065e001841513be494c56540d981b2021e0cb80bb018a015c68081430192021a0eac4f715cd065e05b80c923fa0dcc06480bb0186015c05b8cf707ee17d468440c98176030c062805700060c642c3857709de03240ea819709aa002c66b8cf719fe34141ba85f908560e843df83b716fd065e0628057032d07560cb861f0c4e191c22241979a02135c6af40c98c3e189c21f80bb0186000c06480d903aa0c940cb841119c10c9600184ef1a4a0dd42fc80e31ac6470c1d08b7e83ab000c18c81b58b0e15dc1db41978186015c00184ed09de065c67b8cff06ea17e421487bf16fe0c8c60d4197800613642088d6c81b302ec0628d59000610446ad40c989de13c41a640c186ce493a05dcc95016e05fc0c18c97220e324a043c0b70325015e02b80c10176324c81786e680af015c06480b7236d015e279870509de24b405d808700ae191c65880030e0a0dd465c8223195213dc6558513196a32e427684ef0ce631c202bc0bb010e191c65880030e0a0dd465c84ed044632a427b84ef00ae32940448cab0a261c3414e8ae680af0dcc00180bb010e191c65883070e0a0dd465c84ed044632a427b803b00b202dc30f84ef009e04f403d81fd1956144c5f180570e920c941ca80d907e609243a9809b09620cfa02bc19700b2015c38887070e8607540da82b70a85021e043908b0e09191e27784f121690dd61ba864686770c1c19d4705900e476c38240e789da13bc073471789da13bc29a8531124d03a602780e88e0b031c0608c988ddf45e417a446b88d63552372cb370d7103260648cb28dbf35949368d568da713642fa86c0859f15fc276857709de15443ab85fc8007000c38b82cf00051b3e36f812c8d4704ec0c9464789da13bc2f98ff488d7358c2148ce0859f161c89c84ed09e20cc2145cd6f0d46357a071c0e3084a109c66e40e39aa610ac66f40998276466a046c4d91ad901f61e083c51aa1000e0018ccd00fa33ac3b4815d19f901f603e8181195d01f603e8cdb009a000c666808d051501f61678d47009a000c66680e31a96026425d803d01e2415c03e808719361c6c062809d0dc21d549478d4506930da439042cf81c602642698d4e851733ac145817119f9038e1458cfd01c633ac1678173205e32ba071c28b19fa000c66680e302f632ba167c28b09ba0262145cd4b000633342c386270b1218a42bb816302ba11e41db8ceb1a6e498c170828b0e360b1e163846b05ce2c0a163cb93029a2c3a145c2c70131081e30f8627009e014c22041ffa39a319423e8c48821304240f941b1809a45d2084c4ed09de3162074c0f120ad039e2f785508133498c2c3857701320edc6a5862708e6129a04ccd4b013233ac23585870c4e11cc0018ccd0b1218a42bb861902c633f469b82e10d36130459982e7186d02660018ccd0132058464d40998b0e189c2398d4b0aee186404c83b70d36129a071c04d0119002e27784f1040d000e001810503ee07d469182931a19000e0748d470262000c66d80e510ce0424375800b0e0a032c0d88d231a2a022638687b0801703940238d47026200d427784f10dca1bac37786d3069e32741a98d450692108c08b829b053a07fc68a400381d2351c0988035009e1f3c3c986eb0f4e000c65780450d9e1b6c0058d0d051246040848ceb01c60a2c27984f100760b3a005c0e91a8e1e9c01a87cf0262000c65780450d9e1b6c3c986eb009e13cc278803f00160a0408480e301ce00bc67580890517326c145812c801704141498d23008a04c401a84ed0532479c68a90191a99000e3c986eb009e04c40018d0d007e191c67580e710ce0422001c7930dd603a46a387a70f9e04c401a82890212000c005909e8f4f02dc05f80c510991e4e0748d470e0a1e4c06581b11a4617e468a479381d2351c3e78131006a1b4c0248d150f2601e43d34793806a03a46a387cf02621b4c02587931a891f3e1a7835f06a6)) (q (ReplayFast.packedGroup 6 0x76e0ed854b102919ee33d8c0081d32b3c26e4005800a03a2390c0050e511bc600286f08c2300143084335800a0cd21e1c0050785170e00285c28dfb001437e4243800a090a300c0050c011976002865c861b0014186471b800a4c8a283c0050a0d1c3600290068e0f001498343ed800a0fb2382c00521451c0600287408dcf001492446d9800a4a9a369c00525291a7e002915a8a3b001428e4657800a400a32ac00520c5086e002821a8c9300148de4647800a43ca319c005176518a6002905c8bf3001485245dd800a41822b0c0050ac100be002802e80f7001403d45c78b9a0be22d4c0950725168634089f283c3173c0f0458b800a0dcc39643a9827e1e8a059c4bb01650e0634e83a881c716541c040938126038a216c63b08591626008900e86770d4419d454984e2010213dc27b1019150e008888a8a370044505450f8022453a27bc01124051106008921e881f004432443b3802247a21d2c01117350e36008933c870316dc8444375802240321b0c6330f490c1631e8304801f003c7a6431b8b0e162a161d25900050a5e2cc8df2852b00141bb820521490a46008928084eb3bfc0bd8e0a8497195c12342319d5605f4710422f82e6370a10cc47d0916242a0eac48906463eaa0e7c6150c3611020e1c4a30c0d069e24f860682b3018402f819281c7001410c815881830a7c31640bb80220a52057c03301721b32036c66b087501ae1559185055d01a637b91f5076208bc28192a480cf193432a8c4680bb0d641b08fa880830044148403f802209d414b403d87aa0f3458b403b8b6208ac11881a7039900c600290072271006649682b0802f18ec242910f0e250056013838d12d238341db40138a9217da003c5750b0a08ca002d2fd00ce150c00388430026001c00288470076010400a85f3002e167c1d88830802f001c2c4882d000a211c1738016802b001c2c4882d000a211c1738015002f42bc0028007108e18c400b87e10ef61fe42c4882d05ce1f6c7fe8a910c1a19d400c884b0f82277c54a8834802b001401d85a7007e08bc00388470b3e0e944184013800a001c4238843002a20f42cd80170032212c3fc806900ce004c15e882b0cca00c441c80b10326062c77e8de305de20b40c0840e8063001c00c82491095005e0038843000e14ac00a883d0032212c297883f0cc2092441c84a11065001e00c8007057e256200ac03f00820c6a003c007057e0054018892a802b208431e8069002a005c01f804100d6168402e850f03c2185430e82b510be0ac4156811f05de2a5444481f309160c12018c2bf10420bac2d390d70fb63ff494290cb1111001e00282bf12a9001600280e3007a00fc0e190d4800b19fc033806b21d209842d180bb24c6173407180af039e001c034806d08ce4bf4060803d007600c4020883d10861fdc2288fb11cc6368c70f82c3058a0c8405c800481c702ec033803b007e01ac35882610455001e003891a817700644ac80bb057e212a05dc0190176038a0e7ca6d003343a400c806700d609820e1c03d007e0a141438e3c833f09943b840198032070c2d192fd039e495410a819e839f00642d481c30b4643a401d803f229a4bf4060804103aa20f4421864d135e1fc40e785f5076620c451f837b1065073e874824f0b52171c00c81c325fa0754421864d135e1fc438e9043039e0af441582c90b461a7434986150c3a429a0eac24f0b5200640e180c10b8e09941729285057e1dc4399864b0caa1c7449d91b92086073c85f85f12562233c1e08f848387255497e82bf108d067e44482bf105901561428054803300642d9803b007e010448b40198496067c00c88b10a1a1fb40ea81c2849700640e587db1fba14342fc419f8032067c428885f1246072a0cfc63b033e00642dc803d0076452c24784851142055c0b641d580321b14125419f83aa200400c81cb0fb63f740cf41d5803207541ba90d9109e18ec3dd43758032165c15b41d58032165c0ea82b785ce02220eac1d50032072c3f1878b04a62a2c43641d58032165c43492d7038702ec418419f8a1a2082044c20b070101762d0851a8033022415b80190ff6217c32689af0fda1b140ea81cb033e21441ba88548033177431d8019104222242e3820b05ce436c34f859f0fb622c48c4837509ed006605d805d00320bac173882c80bb0afc3fc40198c9a18ec02e8015002600642e389af22621fb42cd859f0d8a473c30390d3114e0afc0e188308bbb02ec13b85a90bba1f6c7ee89af0c9a17e625b88ce8bbb00ec01f81cb0bba0bac4188215248d17760e59189239e121430390d313e222822d4c4b7100916262d390ca8113207404487db1fba26bc32682d6811320742e38067008201ac16b864d039622b413092ff20fa23fc04488848a8701ac13090e8856f0adc15e88208a3700fc0208b0c856f146c15b90710fda1b140e5854325fa20c22a1c04125fd0ade83887ed0d8a072c02082b725fe22c228dd2fd095e0ad441b44f7890a2412258c5b90bb90dd601d8041064b0e2c938431b8b42142a0eac03f0082216442d85a10db20752023c04722190a4e0bf8db683ab0af415f882a836318ec39d41978c761d1a081ced11e2503ce33191ca81d71a1c36040e392b20af443240d98f1a1f02064c66b002209bc16540c18c8616a205dc01104de4be2044c48505ce) (ReplayFast.packedGroup 6 0x38841e08fce86d30da41a34555877a0f046d7422590c608920f3d0f903ce09cc02043e987d23ad40bf8e8087d305d44644225975e2e9a03ac8ad00e902765b5848516e901d622e80750282219c04e81630449027622e886700ea050411280750282118c1b788670ba644f443492ad08ba217c0ae929d097646ac42188a70f1a020404e43db8f9a3ee2150c0dd09aa1912097cb2105ca292203ac8ad00e903f61ed8ec680eb03f409e92ad00ea219c07e813d15ee199435392d3267101d607e813d255a03f457b866510ce4c74353807523b644f401592890ba64a8c4238bb50f1a210c1ed812f1eca0bec442412f8bb2203207ec075014e219c1f482a10ba603f4097443782f605e46e343e990ce01d415091db086d0a862e9880705410dc61b885a4854301d406a814323fa1354433913d0ba621a403a91db10ce223c42188d1082e118c1b78fb50bb23d520b3c0bf019637e203ac167027a1fb403a4167915a0a84433807508ba059c27083e9220e10de4678301045d0a8603a8143252e22c2145c8891cfd08be74081831bc901d6456807481fb0dcc21b40758ba601d41b9886b07e501d607e879d10ce44f42e9886910ce01d407e886b220e08ba097c4e108b903f603a8867227a174c07e813d25122bdc969929b054621a4445888f025e1b0c2aa40fd90ce44f42e9886910ce1ec403ac5d3100e46ac94b88670ba644f443480750516050c231836f054223cc91f91ad01fa110445c843106e22dcc15f8a2891e7210c44788d108620dc420b8b7316e214c47da48e797ce14b45f748d78cca0bc2468cea303063872467cdb91ba522e67308fcf082e3eba3e6c3c51c310f6e0c08e1c813b1f3445388b9073e0274370875500ba0dc41ed48c982f239c23f6c463255a1fb245ec373076120562e982608fdb0dbc1d847b191161ec440a85d90fd91036189840c9173031406580bf1ae91fb63f68f0a916f0c3c20648b1a5a60ec2361c3010d863cb2063c575146502f606380bc83af088c0eb48ad8ba6201a3e6ce1d1d8e05f4751423184623b223e0c7c1100108be445878d02e21f3411785d91d5922864508efe914f36346d485d91b3d22868938ec4911f391473385d91cc105ce0b98e0a90873f3c7b185d91fa920ae7b1880d9c8a105c7aa47f78fee20346e881771ce11556445882b0f190a2e2e984ef09da1554145482b82e63872361c049108636347aa8ebb03de1b0a406c17302e2371a117c80d1d7504464158111045e3aca445d0111dcd22260bd81791b89221675f81811bfd0ebe2bb8587075d21964328ef090ef1b4c1d1486d86de4cba03ac07900e921ae039806f08c521a61bb855900eb01d42314867966e1172415c1111cdd201e3e3870308c50d5e1ab8fcc83c306940f047798602201a113c82b0ef1087e10f82270b21219676d85d91dd51f0e2bd908c8d2b15d434a472b8c6e1f0c39548638a6a14c45d1412b826a04aa42fc3690695216e15a8aba8123024405a485994620f345214855a5264a440ad4229946e28b42408a2e844308a411048418ba629c429a8a6e8f2b1e540f9481d90823bda1abc35d06ae3e9a142c81d1c4e0a14715484f909e39241448f1c90a337741e28f04909f0a1c1428e3a909b2ca46428c729097012c02480451bd520ce0128832908f0ddc8434843806a00e40198d7e8a6714cc02e8fbb06a23eb2420c2fd1ed120fe0bb8e04825704c40958e24907b174c0a483cf144120e60139330906f0b64316453790d607ca02ec35300b914ce29b853f0a6631c241ac1f503f23c9a419c02902b51e9e0bd8db48ef31e9c77040c7818e1de2416c82d1c5d02f63bc80cb017920c694c802e905b38a42ec8e3490570bf41808f40904337c417e8f468dc7054c01740af815e1b8c8ef481d850e0a247664819819e1a8a40acee71bf205dc744480d9dce05c474448099c163bfc0bb8e9c900f0bf471f47fb818a1fea402cd99017e35e2400cee705fa3d22147c201051d1fee05c8db08ff306ec05d47f79d6a37940be8e808fdb38740bb8ea28fbf36b40bd81791b551de68e391c51be915ce3bc85731ebd1de626784cb1eb5178e0c7819100f5178641388630ef2257a2aec5e30aba1782056c5970c6202b23e7d0d70c7247223e0c24f0f811f367638f0b02e23a8a3e0c2fb1ef502f605e8ddc8f6715642b4807a86cb014c1b2807a8f5701443d5411781ca045a3d8cead02ee388a3d5c6d3005e069405d47a785f63baa3d2c49710811b0e1ac86c2823b0a8c08e40c1a0560044060470b83f21c2a3cac2d707aa0f3c5b940c1885e03023c9c17505271e4c0c082928f2737240c18e68886310c43c98da70736364a3c9c39d073e3eca28ccdf91d7605f474444319f5e367c1d08fce86e30f041de8e1486c70d8c0fc867308610cb60fc8035026247da10ec1a50a3201441b88503043a177419642698cee09a2125c26505ca18f4125473390121cca088c1111d6605c40bb8dce8557013c02882aa8f2300f48cc8b44807b00f458283cf15fd1e3675d8ec70bb23b2a059c4a301651dc6250849d17951da625189b4866b0e3c19a47578fd21e546c5475380ee2aa236bc6d712791d261098eb68e87168c2e686b10bed1d06072925e8e7701440d287068e5b09bc0204729840201021a2c37f068a121c91e4105820a0e8a108c1fb0421))) (q (q (ReplayFast.packedGroup 6 0x10448e186d6840f081c237805300a2013c2778d691a3235542358868876b026c30f862706920da6288855a86b313b427788b3115614bc454434980060c641d78053009e081c49e846b06020e6c2088d588603014c2378207127a014427788b31156112c8e1409ba4c6026c18084d30cb234fa19ec2ff0efd026e18084ef09e20da404d42ff89de13b41128ba50fd22eb204ec3b50a5e2e2a04dc00306320ebc04d82ff013a161c313847312aa138435a872105ee250a04ec5870c4e11cc0018319075e35746ab839b077a027217fc3010eb21a2a04dc3011a0a015c17f84e101360d240bc8ce08137000c6ad83590976355418383bd067a174c35a83df01361d9c3a784b50a8d0cf66ad83bd1ad2000c18c83af088e12ec27684ef04120cf4112832317ce164c5f1433d80060c1c27682d7067a14bc5f242ff8eb20bfa180c003125225144ac84dd0bea256c0018411060234924aecce302ee32e24adc4111a05256649489451a0a13742fa82ff9a520bfc69d495589da13bc10482c3091e12145c54947800610446b249458dca24a249cc003128e358a494c003128a35b236fc20708de014c02784ed09de23a449489390fd21b7a431c20700a6013c00184ed127a218c45a846a92a70e6c6af49519a760bec694494982c6251e20a8cd2928b10446b349419282000a4a1cccf19f52506208841719a124f600184ed113e0c8c471493b9ab6131c682491d840601020b8cd0519e205c467043f980ca017c1fc491388ba02ca2d1c5a3245d21a628988e490b707cc489852f122911be032806308dd11462248450812302442c843e59f4219cc7ce433d86a60cf489b83de864b0f9419248518cd60ac21afc35f213a2472093c1271261090e33582428b934a342e44135826a04c471942f3a02e0bca035c66b00d5192621e80530c910f6e30a861b087d0f061e083da8e231c44434885a87830ef41e08e10908f211c428486590ca0a1c416473d8ce61cf2498c0e5008d24be09b892e8513213c26182888ef300d401c87791c5924be09881351c6124ae111892a925b085482d892b8fda06b21dcc329077121ce9318872924f084c32349238a6214d44f0491d86be115a144ce4b05123c7a439c2150b621a543e18590909b280415e8a50908b29e416b471190d2291a36ac2b5057e2b2a349c69316d20f545e24693879e46a22edc87316111456212842b1d1d0f461e8840194060af452f43558b7614c41aa43d1857e297c15a8ad687772dcc15e8a9c866f168c35b8692841f1c0c32b40bb84de02ea104c84d267d07b62828a2683a721145fd40ad89ce19dc2cb86310a62193c20080ad0fc61f8423d878b0ef6082428a85db0cea07b419b83d1077604dc36a87970e22082c10782bd03a5109e7bc84271d191cae132872a86230c442d4465f884e109474f42698c7a09a2057c65f04ce42b2022c045015d246e2bd85830bed15ce4868eae88a311445e344bd897a15ca48cc1ef03ee3cb247cc45111f11f3e244854d889215322a7cf4d05f63db22a6c451170505f67038e9902fa3b0a29dc54f0a9a01ea190c53b06421f3a48bc57b0b0617ea45ac48b091222d2488c61d05611af677c83011e9507ae0f586bc921f05e4735490d82fe39da142c223050922f645e8ee8870706e40d6424184820e0a0a4c79102920ba40e347698ed230642598be08483090420884131c8d0cc6199833100f249d2485ce551f21241620b8e6291ff3cfc8ae803a8ae73d7c2628ee4899315cc8e084c91dc123ce1c583ee8993132477148b9802248723abc5b70ead22c645884c5097a3bea458cf9d09823be2456c48b15a9229e1b68367062d038605280e0914b222425341a19ada359c2658d088167181c0d080b28c0722c447941a18d3e0682267c8a7099d13d645688fe83d71afc34c41a19172068400884a3093a2cc452a82e503d613d22e4c5c90c05223e452888e917322e430347f78d761fda47fcf87098a3bba267cf871dde133c7c048b991721aec88248f391e613142638fc691e73c342618f0891a301dc56f48a7914e132c2668f7e9193084c01748bd85f63b722e4c5c91e22132478548b98d762292458c4bd098212fc78348ad897a130477648a79dda132477548a5897a1304788488f9e2a13147e848398bca20e22fec57b0b0617f23fcc2730ff103be33380ee911711f42448b90859f15fc2bb82cf0bed22260018319014e06d241cc5eb0b2120ce7508ead0a263a0a418c833107203e4418435786ee0dcc2fd405d80ba0d5a442c36f11790d46001835d06a2355a434c2bd057e27fa433d0ff1921218e48983231149097612e825f00f5217e5b58323179d0ed65c6832318750e261da83891cf5211e1e083bd1bb5181630284bf09823c2a3c6c78d1dad210e0c08dd68f4f382c74e817d1d891e4e3a6833e85271e4c14981790f4d19762eb865c886f1cbc4218d6c845f10dc117424384860aba421c6f1094d028e3189052802b028c00a480d8c560ab2403cdbb1ba91fb60fe82608f2705143c947cf8b361f3a3b8c4a30ee11f3633183808f630b9c9854117824e045a319c13b0f4507860fd81e08b6b0b6431945ada05a16d2034c5ad00d10c362d9830c8e03163c380478d82f205ec6e146c3934e191625187a484330864490848511ed176689f830b0889114e30a84528b4b) (ReplayFast.packedGroup 6 0x31628a852f0dda03147078e13026619cc1af452f9af635dc6b98d790a260ef43398bee8a2b385c2098e188653064410a903b22ee41f213fc58304fe44e216fc5cd04c109fe83e82152076080406f85e904c105960b2814f84fe053c88b4165814e08548e88701208e40ec83e82010b660ca416f911704ee171c0b24329814e08548e88701208e40ec83e82010b660ca21dcc65314210ca60a7815302ca00bc2f483b882cb1c043818261021e036c06b816506521b8a288c48f0d2110962478578853b10ac2128ea6848f37bc14e8dc6833f0c0481a40698a22193403482e5033e099431b824713ad01a6530863105ce193427e8a5d014e28f42e29131209215942cd87f114b21c74481860707ce01a4127916712cd14462d78f3f014e299c15f8a590a22297435b81a7147914468d18f1707921bda287c3730f1113ce02790e489e31734186446b8b322ee21eec49b0111094625a808981122e14128915d145502260448b69113e1a7c2568b788643022444f869f095e2de207dc12301f611aa044c6870111094615f8b8281132c044d08b8509e213cc5be8b830b360b9c44e889b215e02243f187e10fb61f943f38b870f161dec7fe86c70e7e19949868a91170218341248b7b0316153424587eb06420c0c268853d058a094425083dc89e713c45c182bf150a28aa278ca9f057a2e0a001d147000504460b5816923b6108408841298c9e04a2277c4ef0fd227ac29a89ec89df279449189e2875b085c46443ab875a0eac16144ed8c6248ea266c13d023e4a242058478898b167c2138567145912f62598bd288df167c2cd8ba483c730340f184af181911ae21083a288bf169c163444185d60b9c4fd443785d628b2213c59f0b362e2a171c7d906ce42d47f782e287bf00bc32480f104f5005e0a6863b04ca0ba434780170fb615c478043cb96a20af4549420b8416460c307867a8147094c29880a2876b1454213434793ae094c627424388060fac3359237087e0d1c08c824281cb12d407241e3896e078a048c0d3045d000e001809085e7000c17943af80064a7a10fc003043d0ea60018838873b000c45c438f800620c21b4c0032541088600182208183000c060421d800608721adc0030b41032600180c886b3000c2e142cb80060b2a080c00302010d46001876a8693000c5ed433d8006143a183c0030bd90c06001872285ff000c8c942d380061102167c0030b6903d600180f4858f000c80b42c380061642155c0030c59090e0ed83ec841f193c1aa412182460484011806f0161081e00186810d4220da013c027005a0e3c2b041f1a12a07c20ffc0f9224648dc08f41f1985a12a462b41e3896a2efa0dac461101106863d5884882eb0a2c33981719cea05ec0bc8dc08253139c298872a824b0af416b41098b060e4436c8522808f011c487857281cf2c8c1e68b1081cb12dc5e3409d813a210c757409d82ea05ec6e5409b8daa2132046c2ab0485020622384bc80fb18ac32e400b89a6002a02bc5f3041d011e0ba890c80871884406400b86e616b2002c1871041000e005806500c2010c23385770c321a6c005820700860014001831910c608640da815f211d010e005846f00a60134002857f0b0e189c276857709de015c02184d709aa011c23983df0e5e17dc65e820905fe01f424388c08087002c18083488017498c02186f100162292021c00b0086020400281430afe15dc23387a306ad02063af8d69021200140a18003063213b42338373075e356c17f82c307aa0f2c5f240438016001449c83a912a100e609d920480170014001857f0aee015c00580430016015c3788005000615dc30c80390822250464f815d07421a6c3908cef058e34e201cc00502c62502005c047097600140018d6306b6002c2bb86190d361b946b6400b8016174c6ad808119420e7406283e10eca1b6c01c40818006358c4a4800480af00140018319075e136426a89288087135c26a80430bee254c19e4047800a135c6b6404389de13b42a8800509ae13541bb82ce807310549458cd301020574678400b811a0016277809b000a0144029846f001634143df891524c624fc24688891155002e444800b000a13bc04d84ed0072216c24483588017001404d82070016108c22f4039800a11bc027804d12b9002e237805306a2013c00580510086000c01c8ce11a3235546b4812903e20c1c28987930d99001644480470136001404e8606800b011c002809b251a44d43848d0700ae2d2c6ae4057899a181a023cd0500ae001404d845d251a44d42118607008e01ec1b9893a808f000c3848d6906ba00e427784f3024a050409e8cd319c203940fc804705360a740f18d18800b026c00183190aee18640738607034206d4002848b08fa2504470908f0d3613b42778c5303fe14bc620400580060c640d081b51ac6105466988e105a600140b841a18136039c30381a1013b122400184ed09de11f41b486f101390da6378888a8343026c3038d05098a358a073c0e7013635a437892631149039e04d800306320da41d780e70342181a1b4c09b06d2039c21b436981363ffc303409b8c3e189c04d83b506d20c021efc053009a189c30f851108de013c6718cb92166355a180c00309da186410383df07ce0c042478323066e24ca1efc20708de014c02880030c3e15fc36f89470e2e)) (q (ReplayFast.packedGroup 6 0x234c260846713be060c75444c180c2019426d83370927170423144818156209a234c04d018202ac414429d86c621820d3c29d166e0a740d3804d009e11a446a88c502b20a4c249887102ae2304240878c8927013c0268293118a007400d82c902b615ac24e88ba88d30a7425684a111ee15ac25988de878302ac409429d834e0f044af84b705390f060d3829d00a60134234848b078111a630381a7053a12dc000445780a6013c20192dd088a22cc15e866b10a50a7646c88d5053a231422b88c1010e013402784f325ba135c44c848f0f19115e46c846900b10a7646c84c109760184032846709e5069e22b81a7053a1ac4227c9250942236214ec05300c2017c027806300ca124c46c88c5119615a43d988c711a614c4930843d1176113c14e8fc089271afc303806100be018c03287b30932124c27c8503099a23ac2b589088a0723a42b58900899b0f3c29884cc89f315a4472856b11f91336029804d1f760f1470d41a788ae069c462806100a6013c0328467087a130624d88ba88af018403286b308ae118c2e0915488af014c027843d010e236425988ee886b0144027872522a910a602980510b964aea1f0c04d009e0a4a067c5d300be018c12980ce876305ac4d4816e875737640bd81791b7d0e6625b877286ef1934918850c84074544151852706ee4634957820320b50d962a2871886c70af41afc2b5032902060408f5f09823b8a1a7c6a70c2a40b21a6d1cf0c0d0cb600886d305550ca62d982c3042e249a071d2d5263e038a180c4a509222ce2136c053004e0d320f0c47708ea160c31086a6835706ac2e681ab0b0611dc59b84730c424454315861b227a2db4507826d056207847f482090aa2388c0c18eac84db247c2668f1909bd06ae59b86a70cca283a097c27d04da0b940d58a53096604ba0d5c301073206ac34e84f8835709f40d5430184fa1284097427f8b9a0d22136c27d164209b411ac27d046a1a740008b21123e12cc597427d846a0b9c175869d142a09f425084f9073109f617582e7142e12cc50a426d89420e62123c8d70f1d08d60d582eb05ce28540d584b70ce106ae0d58a49035612dc0cf41ab85ca2d9c25b812e835319c4387419f8ce22a220ccc42102d906560cc904114be065448f9074832b06540f99033000106668198a86832b128452341879dee20fc74b41739dfe05cc76240d582d205b406a8192826f458c8d686630601045e0cf843515ed03c607c9162818301440278dc7048e03c409b8117018236ca08bc117009e371c0ae817f1ba1045e08b8de482cf0bec0194137826e36cc1438e00826f0a0442e411785fa3802078c04f1b8e014c70a84291c3e108c2ad40cf84c200ca060c199022d00ce0788167030e3b9c06080330a32033c09f8192818339140c38ee7006603c428c80cf02ce47f40608f6281e33d8c0c38ee702ba39140b38413223a3d82060c4131ec102e606a91fc816f05043a8928922460302024c141253a1084078902b203a10bc1ce40338092391409d8167103206ac6fc8f4f0d46481406a8f5d1b1a04c405b8ebb1fb23d8c151891900664a347b040b78276059c40c86a3240a3d746fc80d51b1a02dc36e8194816f0124722816702621a8c09d92051eba02dc40c81ab006a1ba4385918104da3d9478d82811056140c93b40499a5e03c409d8f4f247e108480e816301820a8c6c68f611ec63cb448c8137009208d2019c0b9006606a211ac0330276059c3519205016e033c7ae8df90353431c11a416782ce06a409b8f6083533d3c0b3827d1d12361c13f929d035109fe0b3827d1d1234bc21a842f0556004481581a9826239120b3c80103523d8426a8f5d04fa3a2413f84331eae0ef41a9804b1ec612ec1968ebb02ba1d447228035248a059c7a782a312320ca4996432d84fa3a240d48f6104fe10cc7ab842309aa3d747b184bb030237e47f991db1b1909fe13e8e8901323aec91f802303024ad46fc41a984fa3a240d48e45253a06a4722844704fd0ca61cf832884fb200413e9245030637e2194c15f1b1909fe7b18f6108223d5469781871dce04fc13f8e8901e2108480e902b073a101426d836d0e0a072619781c90e5909fe0c38ee702ba09f60bf8eba8353104c7b14195846a3d8a0c3c1870f810596241848f188104ce0c58606825b1a7c0b28215207607042d9907d04fe027c0968195014e04ca0cad07d014e085434283ab02de1c9c53985f514ce181c509848b08fa4d02099c16f071201dc3d1412d84fa41f410a903b0382029c0a7815d021e49e4992807707621f242fa80c5911e181a04fc165042a053c83e903b0382029c04f8739021e49e41d883e70e05027e10a903b02ca06a413f827d004a41f484581a50382065401682010d3e029c0c8818f02ba178c38683b123c60d94292809f04c21ad45a4409f8322063c10a903b20fa080405383b106ca212c442834f09760e5419485d30ffa0a6c06281e3084604b401987fb013e1b843aa83e11cba397c09b8362825b212c6c08d851b0635c46be8555017e07bc09b8673119a1cf2062c84b03c6108c062812d017202fc40284131b3504b6096835f07c21d9c0998da1065a365a099c0350266104c36881f91b490d7e01a8d9d1b3236546c4813324f904b603f812d21521b743bb835f1f6e0cb47e4435f8266104c22b86731f99) (ReplayFast.packedGroup 6 0x4474358829b00d60bdc0a3814f042a09dc1588019034a1cb4119810f02560172046c4bb08ba19ac88e86b10b62150c0a081cf005a0094109827904b2023415887cb034a0bdc81d8233028e087c3c6405d8846087c02e818b106a38dc1428e7d020637847198931015225aa10fc18b050a11f42448a2c839f050403b911d251a1ac40b780a707e211740508065014e19ac89a85b10cfe17ec10f81cf05ee01ac04683430de9073e0a38fe70622111201dc34f065a12ec2d883590d6217c401d845d226a4ae409e866b04b2073c47f4259842609e4236822c839f0284053845d0cd601940e78f290b6219fc15582b10c860ecc27f84e923e20c5a0e7c08d005e053c17b403ba2ba00ea060c26f253a0e8a01dc32d06b217c4358834f0976030412c81cf1e7e0a54152815f007509667f391550c2a18741df41cf8cd6455479f861d1046073a060c32d06b217c42f786b1069e16c412c814722aa456430a861b0c3a190c27482f7055a0a6427f91f1045a0c5c23c8213018109668158359097616c433f839704b20e3c09d80d4871f0d6419685f10bde0e3a1cbc32d0be217bc358867f1fce21cc0af838f899e0bec264434f89460d3a1acca1d06590d3e196928322ba4c5a19ac1c50e590cbe335839c864b147c05385b1064a1f1c8f98388865b457419484a114890ca615f82d6864b029c83d88ff23f21bda190c4050b51004e2e583eb002506762e6845e813f067404f430d84a600ca005c00b06590bce0058328813f002c04f412d801604b2167c00b07590a7600583de8487002c12140278016009a14ac00b1225015e005805684bb002c29d40b3801602ca12cc00b071d095e005825c80fb002c03e424b801641a2123c00b10ed08c600585e28127002c0494031801600c2110c00b0b15086e00582948433002c30841eb80160cd20d3c00b06b1067600586fc8327002c30041798016141a0b4c00b0e19056e0058a7482b3002c383411380160fb2077c00b0dcd033e00592868183002c28e40ad8016195a043c00b0ca901ee005821a80cb002c323406380160b3a030c00b0c51017e00585f880b3002c2ee402f801600ba029c00b00f50146005830c809f3e642638efa809b22c43034021801613c200fc5bb015900760bc8dd680371734161400b819e006c00f8059009a013c005802111da007411880c1090a123c921815a8043013402c801b003e014c027843d09aa0a4a005c01b0016016200ec04d009e1364149401b8036007c0308059240a018400e8021021e05a200dc01f00361a74026804f02b21fda010c08700b1007e00f819300361a7401081570d85008600d8871093e21fa00fc193028a006c02c805f00ca0084028819d05a211fc3f985bf00c60fdc34e8053003e10a408985e101de1ec412588e2833b006c251883a80c7006c251891480a300840c9805100361a7402c8061003e018c032915514ce16c479f861d24de119c0f58607086a17d42f2803b23e20bcc0af86bd099622f2043ca1b1c120acc2f583f8804300840c9805900c2013402782e7240a201a010c2c9032601448ae892100361a7402c8021009a013c0328159116a08642d992ff05ee0cbc40485050bde07aa005c053009e002c21e808683270164026804f010e13cc26a817589a608ba043c0870035056e00d88a308ae0c82093c69d03c5033e00d8423010d030646d848511d90216507848507a10146026804f0f1a006c02c8053009e1c9c21e80868017017c0ce800a80370214000844f010a0304000812700b2018428786b500c2017c0c9801d0036056c35a817500b217bc02f8051009e01941f8838b019e199497882b0819f018402f86b50326033a0bac06100be1ad40c980590bea17bc28285e50d020084031806502ea163c1f0885526aa088419283f082eb017c35a80590bea019483d83f082b7056c1f040c1810a030409380590bea017c032907d07e1033e026804f02ea0a72060c001010b030404281a7019e017c031826100b2019483e83f2819f299c0d38247019e0b9c26040cf929e033c4134247809a013c4ab41a7834e095c1248157048d095e0d385cd00b20f9c00e801b00420e4c22f815a834f173402c83e7003600840d381e10726117a0d3c2472109067603080650925044e0298051033903060428113009a03040d3848111a9069e02c805f00ca0fdc2e6834f07e1044e089804d01820f0446241138916044a0cec5451349049e02c805f00ca0fda089c04d00b2018402792050b55021623488d880b3069c2668515034e016428184f90a32033c02f806304c200cc12c825710061fd42dc85970cee0134060806100a20074010804f00ca0cac24781cb084a35ac7e78f371d563ecc3f187db102e0f4c18e83971fba4d7c3cb92c3021e02140ce8e650226049a28ac053009a145228cc4f9019e299c4134503834e133402680530a0614561b888d88a07456402981a7009a12bc1b888c089f3232c02680c10156207a266c059034e13342b488c700c601942ac805300a2013402780c1030620ca266c053009a0dc2260c7ff019e221a02cc1a7009a014c1b884c111aa030402784cd09f22a5446c80590306115c2478eaa89f30184032846309b51336029804d06e2234c0308053009e019423389df087a3aa47e1842b11751306029804d06e20304030804f00ca)))) (q (q (q (ReplayFast.packedGroup 6 0xd401580ce806b3e347f98d8e805707a40388d410092394401a83bd082e3fcc7bb8d8f005602fc8db8e0080570d4c02586cd265a1d341ca92a91769008e393802308663df47c283bd06a601140258423027640d42108e51006a18cc01980cb0f363ddc19d8745005604c402d40458172363c07b816d01ee394401184331efa04ec9228e01078a3dbc15186331e6200cc48c81310476479402240f79a820122011c13b023e02647608023256a0a32015c1ef03ee07e40fa802b1e623d247c78f2101ee3dda0d4d29d03521082015c1f500563c820d4c32f205500ae6a081ef03ee07e47988f4900563e3a07bc1a9052208046a080f703bd06a610d8319120d0696241848f1891068e100805e8057478c015821c833f3a2c0c18dfa83130ebc17841358b7216ec5ff412b8352067a08ac0010d7d040e0028bbc802f121400b40a183b206b2046c301165501e624b84a11629002e20185d70015019e033805d80ba01544c68999011a266c03c869d000244f40508b091312262c3d78979132d02864cc8055131a112c49a80d912e6264a046c99900aa2634225805d002219447048f3f066e26244c9887d132d017602e899880ab0154002899a80ab0154033c9910942262a02ac999011a01544cb85210a5614d44c589930956263c03384fc811b26744c58001133201544cb8631227a2c24046887b090a247c4c7408d9332193c02a89970b2e1f8c23d878b06a9015602a8991152a01e64c584b71339019e34385050469015602a8497131d015602a899d08061a044cc82bd12ee0cbc02ec2bf12c5015624f898a807707641c1403785ee3bfa00cc21305d900162d882b30032174c01d812d000a2c6c303805d0cc2173c79f805520b60a6401b871880bb001458d8607007606dc09680190ba616c433f8f3f06d6015443990e323b601747ec87510ea6180a02ec5d30aa2233c0e6828a80ab1f1c38183d90f46119c30140058032017401d812d029e051c2e985b1022a029405091551e7e0dac30a861b0c3a18bc0af8161220e1ff4095800525d224b43e38703207e1fb4017833303d20ac408f85d10baa0b1c188884b0876174c2a8844700ce01e402a8377032901e611280bd057e213c1e688e680cf174c2a8853300ce01e405e8225011a213a05ec8410329023671b83d7079a4aa43a686cd031204d41cd8ece80f338e479184171e49019e769817b1bcd001601d836b022a02948838f3f053200642e98147029e04b42d8915514fe18743fe812b06620694425822302c2057c25d861500ba0234016926f00f207a415883f3034602f42118005044a07343bc8227079a019c4978e430e7a0e6c7a84067888e12bc033885f17aa0d845e740058b623cfc00c85d30256154401d8147025a0454052915506d60234016926f00f20fcc0af822302c218bc02e8103088e0ddc0ca800510c907362e9825309dd040e01d80190b6204b408a836b02be174c0529155028e04ac046802d24de01e41f98f3f066205841118551020506962d885d106220b1a095cf3f007604b400c85d3029e085408a80a50142455430a861d06d61ff4095905b0532057c30d8a7f0562068c0d280190ba60aa410141a589ba406c21d41a3823e4a24074412b8e0624ac81f87ed24960ac438d811e822b00ec0a780190ba619fc4398703021e1f1c10a85b10466080402980db02dd040e0028f0f105a105478140a9919e0bec403405d807616c402e8001212102362e885a9058d01a6412816a807700ec58d86070032455479f862f011a01a415f85d307de1e541c3848901523e041728b50815316542e98489064607547c087570616488417285da80d300ec58d8068811b00ec58d806916363cfc3038019011a1284514408d832a0ae42508a40807700ec536805d80ba0062034c0190ba60c9202ec5d314fd00ee01d844d007600648aa861b0c864504440830901ca1f5c81081590b0605140ca805d0a5614b425b8bef056a45b40ee8aba80bb12dc5b9873305a100ee8aa8643007612dc15f8a40807700ec8aa862f0c36193400c85b90d3a174c2ca853514fe017408a8a770e961e6412787b70faa068c239847502be1f0a02ed1550c3600648a085b104a21f5c2c791a28077006479f84af115e4c444c782bf06fa01a45164019803200ec02e82d722ba299c00084b7057e2912036c4b717a5017600c86068077296c3034019865a0d3c00c803b0bce287201dc5cb2546084401d91550c2a244201dc695014a173425d803b0d460a52027c065065d00ee2e592a3042217348aa861d0cd612ec15682f7028e1b0a00cc34f065a12ec2d8803b0032017408d8119009e00e450e915d22aa3cfc2fa850f2056186c0b780a7014a0234109822d0372014c1b3806c811b0fc403c81cd045608b48f880a50142084c167805300ca229a027c5b10e8617ec25d81190f4619140a382f7103a12fc027405d803200ec19684bb0b6201742fd86330e8612ec14a405d80320cb425d928300720a5200cc32d143a0cb41a7803b003212ec02e91550c2a1874046925d055d02363588fe702be0f6c14a405d865a0d3c358805c80d709dc17f82b1034a018202ec5b122ba455479f86150c3a0abc15882f70532431200cc4bb226a0234233821906de426c2d884bb011a119c1ab91350f960dbc800845d06824a341e182190cd6) (ReplayFast.packedGroup 6 0x144c29c4035800a003c07f8443025e100c33592dd0d06028401a843b087e0c2c0d48240806b1f5c2c7857b02b200a407f845b08b24c9401a84d709a605bc8ed825701c100d622c845b0fae160c01a81308143001407f8443025e06b40114035800a003c3eb9301030e00d420785010142090a0e9c153222d06e624e8497181106ae2518bba83331dc43b441938b96014c2a5813080c700448a28063223105de2e981ac8277045c09d931c82830504956411b82ee284c4828fb081430e442c7861d001e116c08981db25a2114c08d80a1005d00d627084db0bfa246c0a18034830f408409dc0e903f504961cc8bd7095e2ffa07fc0c9001d03c6310914081d318ac13c80ff0325001e8bb8006812b06ac0cc400f801e025422187d711ea408487782010422135417a8274801f025426c84d32602081c07485f5166e110c17a92dd0d6e30bc25b83bb03a6123c0074095812a03c426e8751204103c60789020812b02540928b37028e0bd2092c91f08860bd204ac1250fae40849808095248a057409d858f0af6091c0cf8187237623c416d812e830f1164118413ba042057492287d70af6110c0ac87f9033e04bc47884d70d31049626e92dd0d061f5c39a84e10af6160c4368125185e000c3c68187027612dc1cd83ba824b06e435b87d3024a06e610c820309c22cdc0028a2281c308b407081b900a5080e10187d70af64c0481081550886174c0ae821b09ae008c34c8247025d086e079821111e21ae210cc2030ba64b7410c819109aa406c21e42198fae43bc101930102ea081a108d3010806253421e90b509b5081e201894d087a42d426e42038ba603a696e902101e21d440748fd8840303c43a884de83f719ac16541f985ce18c433e855f0e6242ba0fac52b0a6a141404341ef942a12b450c400b8cc64c04005404184e606fc02040838b7a020a0f4c33503bf22342d980a702d2077600c824a83ab0f345c941bb94920afc5fd4179857e298209cc15d0a3504360bf81811b8503ee27b817881d710bc19740c18ba61f1a059c0c90181021e07d813915b6043404380a315d203ac0768ac4810f021c56880b301462ba40758ac5152a125c56d408782722b6c34380eb158a028c574810d0806173433186fb2102103c1658207010d04e60758ac501462ba454a80b381662bba086c4a315dd03ae24e8adb01f62bac33b80a315d202cc57786b50b9a1944318844b07fa12a456886a70d5a44f43108ae72282139c552859f091e1a243f08283140e446c17840a381d62b6c059800115d604e457680b315de44f4573810d00460b9c549911b13022b4424280a2821b0434575413995d603ac56d80b315de1acc50d810d857e281a075c0eb01f7001457640eb81662bbc0c684bb0ba603aa062c07509bd02de35f8022816712dc55b4093923a014a040c06b01021814303408189c201ae04980c5010201ac05b84df016503160498271018a0fac11887290272077c17040c5821a4812049c0930bea01ac28d929d205e02a2049c5eb0102004426c81dc8103446c0498271018a1a848b581390126031435085f50d6a008400885a3016e181c2538081269e13d2062d11901a601ac049866501f6031401080110b4602dc26f81d4818b09c41d1815d2231024e342801104e20aac0628409210a4d0c04985eb08e2006a062c06b0022008434282710556173418a845e80d709c4008806b06b6198c03d85cd04e2004422f866f00c101ae0f4800904e20854170806b016e1a14197872d018a06ec0f740c58226481406241ef82a601920f4c685042a0ea413882e1203e00440f483e705f20cbc1a8832083d317ac00881dc827305741d1406b842a09c40088685203e0b8409c82f90cd61cb428d806b02c20c1c27541398272146a0eec69b0d750436086851a816f09c41d18141043209c40a081dd016e143c0efc91d0af902de0a08373016e07a423140b784e20b84342901f016e05740ef814103ba0dcc17c885108ca134c3e041e9952a119a0efc1fb00810776394822083ab129c3c641cf9b9e060c73741cd8b660e220e4c005035b1b9436040bd824a1f4a006c215001a0b8413b91192686012a006c15f0019012e38884ad07a1003610a84eb001a012c35c81670045003610a84eb00961a544b081b7001a06b431186630d4219841708461039249140ae851b0aa20734104802305d602f442241cd82ce37fc0c18e90839306b434a800d0d421f020d6c2150d2a012c27586a7166e1b020d5c0f1084205ba006c00d22a1006e340801a82ef284c2098ae482773a5470181771de904de5da832b06da136a098c257118503de1298780819f1ad450f40bf8a524acc29140af8cfa02ba005c683001502e646e81aa814716dc05140ad8d0e09f2038c62505e50146340813680971a14439403b842600ea024c59708dd0116028812c80730a1c7324035843602b426d402b9f3e19cc7d240238056008c749895702fe49147604023804600ae4b787cb0f81008e011802b09b6008c0158f891f0a130c303402b80723e340118f89082639440158f8d00463e246a084111eee0db489f81a88057008c7c48f8d0826394409d8d4102d20f8c8158411035210847bb830f0391008e7c6802302764a74728841725a63dda011c4331efa008c22c84231f1a13547c284bb027635040248e510262)) (q (ReplayFast.packedGroup 6 0x28c2d3800308be3f5c0f2822506f202ac06742259bde3cd416083c5057a2ac2055c22506e2015c05582dd158d02ae0558e150a26388a112cbc303a22ac2067cb370cca1984331864b0066033c46180890a5608e411e823b046e32fc65d823f05660744112423f8b3e1c543cb87a10fc608fc86e82dd857a307a11fcacb05f63f8211ccd1d1bde3cd468d8239047e0f141548bc30b3e1ea20f2c1e52012276a051c6630cc2199418b82dd057a0acc56482bf0146280218bc6630cca25f415e89c885bb2b2c16e835e85db1994331914501350b064e480ab178d08363328663041a0bb4159420d8582198c10683158c460c548a842c18cca198433182c0862b1a8401142c184e20b044f8849715810bb615e829885bb307c4e482d70ace038c60e42c1857a079c0c5849d1596307c4e49119228a074409c86a11db10a5e17384a1093a2c4a106c2eb05ce08340568491142d0836250820d092e1274526420d832a055c16e82bd13fd02b60568a1883db07b45888297041a00d412841ed83da02242598afe83db07b414bcb03095a2bfa0f6c297161607b43eb42978cc60924106cb0509422bfa0f6c5d303da07242e988f307161e442c1908100ea181c7e587cf1f9d07b62c181cd966e1ab446b86a6830f061c00741bb85c6083c06180fd167d030e9938a63037627640618c5104a6159c19a811500661f1c130903f01be07345ca83330861030e9938a6304e2083c03585672232053c2d38c4305c6030c2c4815f035e06fc1258455172906ee993800914c5041e000802281cf039c32f8ea481cf197c2158fbe8187008c04082e7167d020e163802280ff0bb45d0848f04b100760c1801c80b71b2459f8067166208842cb92dd1622072c47d848f0fc62d543ad878b1646039c1bd846b074e14ac0f68b110442072c3f1878b08d6150454587e10ede1f6c24785970c6219dc448889500b6182c304841908361b2c18f8107041a030a02dc2210b2e2c440e587e30f16020c3b0875b091e164c2de8891112a13b429f854105822c8c073805b06f62a2c14b83a70e8a0c74061833f00fe0f1a0d0c02500520682002c00503750c46002934082f300140bc4125800a0492042c00501090c2e00290aa826b001409a41a5800a0692095c005025504be002812e82cb00140b24309800a41fa183c00521cd07c600281f08603001474342ff800a23e2179c00510cd0bb600288ac838f00140e34229800a08a2172c0050d190b8e0028c2e85c3001434b42db800a2ea216cc005141d0b2e00284a6858f001435d42b9800a2b62159c00515990ac600289d6855f00144e542ab800a2c82154c00517910a960028a48853f001463d4299800a30a214ac00516c50a460028c68851b001461b428b800a314a142c00518150a0e0028c4884fb00145404279800a2b8a134c00514d509660028c6e84ab001460b424f800a27d211ac005192108ce0028b9e845b00145ef422b800a2fc2113c00513f108960028c20844700146164221800a2d9a10fc005184908760028bf6843700145ff4219800a2f5a107c00518ad081e0028c4e83df001454441d5800a29820d4c00516e9068e0028b9282db001451b4163800a31020a4c00516a504fe002840e8187030c85b411b823604fc7c984131ca504fe20a84111cad046e4858f9c81f700140a440dda3b6201a05ed1db0f961a5204bc13f02c61e8c275409384f211b201dc279007500e60498039166e44f433192e5031e081a049cb370072420454a80930f8e02f40b1869481272cdc1788663227a00e426d8a7b053e03748d590810b0616142ba8a950d020fcc04b811b012610140d4409782be012c34a4093831e046c0b1902b012e1d8c04980fa8237029c0b640bd966e136c1b6811a8073001454a8039166e247c26a91ab017a2a3c10c80fd85ce008a05ec039166e2a5402ad2e50179012e06d8006807300e459b891f09aa46ac8408583152a064402580072272057c00280fd043601540ea8bd680ab0014241903c8097001459b8a95123e00cc57c834680732cdc26a90810b0644e410e8b37123e116426a90810b0a00e417882eb05ce0154129803303461cb40f740398b2e247c89e866325ca012c0a2875102ba057c16c85d9074610c421b8485085a00e47e7879f0f6a065442c820f1451012e17082710095087659b802284373b240c08e20843300145af8b39163a12142d24211800a0952103c2e309b5080e0d6864107fa080c328826505d2157c10342098d5a1aac2c18b4c840f0994174916f04d21f6c2b792be8407080c30381ad07fa19041038b37227a1d1c1fe842315e2139c32d82690b3e165c555897905ad081e0d6826505d20ff432082070a122bea103c1ad07fa19043a34203835a0ff432082030e8e126455d4203835a122c17491cf0fc20ff433b84230976117422486511ac20a0a0d6c195057a27fc0d684b3140106b60ca81ad0c0e0af4100c4a113fd06b60ca81ad262a076e33181da83f712142c941db966e2c9a0d6c195057a06b42578401001e128c50241ad832a0af425a8a0082ef19941244131a05e46ac27140e1800a05da051c0050c62174c2cb8253035a00cc3e381f50fa2215c2828fa50f6e028c3a584fb035e152417840a1800a02845078363088102860b387c706961f4428280050aa23ccc7d28f970412) (ReplayFast.packedGroup 6 0x51c0dd405784ee08d488b809f028a015a02ec0030045016e59b80f10d4d0126812886d03fd01162c78029005a2f042808108805f160c2c7866b088a10fc22c90ed0bbe0ce2010cc2709662fe200dd0210111000e0228049005e000c010809f00360bac02d8a03086e28f42e2858120dd016e001801b004218ec13881d300820bac04f84c5005e016c032833d0cce0174247906d096e2f4202ec4b716d5016e00d8127005d0126017869d0006006c13b81d3009201660f18685065e1cb40df806480930bac00d80210006027c022802f032a10dc4b385810f890116257802f800600bc0db8021013e3f9c0a2801b018617fc3dc402f805e0b8c00d8003005e030c010809f008a44642b384850c76051409c808100921a243f08057057a2bbc43c8aae80af17fc5dd404585d60ee2017c021000601ac1248054804300bc00d82cb05d6006c0178021008a015c5178a2d092a28e202bc00300420b1c02b9118808b000c01082c7008a4464303848d00af146c0ae805c808b0084017801b05d6015c4b882eb032a18c484987db1fba006c0018497018619344d7896680430bac0108003036e14dc1b182008043000c0db814f00d600bc00d8271067a446402081d300ca05141c680610596181c0ce8020805f000c02c8271042a16cc0a780452076074c83d8583038a06fc017805b00d60b7c19e830f01ad016e10a903b038a01142c1907b058e00242a187a30102098406f913880b304b400140578452121c2468a5680a3097c630400da3f60032010c0030ace01ac19e83fb036e006c45b91a1081a014401087d3010e01d431c80e715820d1404440218036127401085ff0111014602280a7018d00866028c071386038c601401b828e000e010801b0006181c3d281c30043014405684f700060b9c010805700b50086028801b015a0b9c0b38059002a008402ec2fd1e29005607785b3014e0054034405985ce000c02880ad00b2016e010888280b313dc07785b3014e056c0ef81e9002a006404a81c503fa081417a824b2426148c15086490141014605684f70036014400182fd00360b9c01081c905ee153c77d85f109ae0f9459d84af16c9015e2d380a707ce0772028c0ef0b66029c00a801900d213641254021891e07b200dc00305ce006c5b2801b015a008400d84a303e5006e00d82e700a2122c2478607102207b2028c00300a2006c05682e700ae2d548a487e10ede0af454d826f019203d459840578a0a03bc295854503da2c242cf80d90c9e13b459880ff13bd014600d82e7038620440f681cb0fb63f743e2805c80370b9c25285970036072431882e7000602b402886890fc21f6c3b78fdd0a1a015c4ef82bd00b6023454d405781fe3e8c598808d05e9014600d82e7015a122c247860703da03bc8ac92ff111a05a418c8067066a03dc1e5401b85ce000c0568b6505ae18ec00d8607004303fc072401b8916126c3dd802101922a5a001c05900ae02b40d782e7036602140f6848d0006032407640038cc6169c2e6868100220404001839d0a86101c20280d5059e025c00d816b01160e4a001c68105e2000c088805102f901660568057035e169c2e680a70032016416980ec8367021430341af810a0a5c303408d84de03d2038c0a70032056202bc08500ae0b9c5a2808d00ae02141738b45015a125c0058b3880b3101c02c8070810b073417380570b9a2c7425284ad1671015e05682e7010a07b402b83c9035e056c59b87cd00ea136a0d7c2e7010a07b402b83c9035e456403c41afa2b21df2042c63b00ae02b41738067079a16f4129848f20a614ac2828b1911f62c7a02bc63b05ce06cc0f680ad0b2e019c129882f0f6e1ed43a586c51daa21ec2428057014e16cc077803315321f0c59b81af076e28d45a040578b66029c00c80ef0ba61f1c381838923e605a402b815902b61f340fe8719162a021459241b38b2e0b9c033882f0ada1ed2056c2e705d6285425680ac821b04340e7410588960ff4082841c81eb0414193403f81ea00fa07ec485060903d607a80fc8043008459682e7053103f60108b2d01fa0a62098cb3703c103d659b81f309422f1a067c48b0609008601081470371028e0ab8fe6804307cc010803f81ca30aa010c00705de026c003805505820bbc56589c9028e302414c8271007e008498781e7183e02240e884871bd9021658487af1675001e59b8893000e17340d9894b010a1e7488a91ab1141001e0678007166e224c05180f4819f2cdc00380bd090a3e8a05ec4ad043902ae0af8694800f2cdc94d8b37112601d409880850d52033c055819102be001c34a4085966e224c0558fa3019e028c311815d07460212051cb370411015602a80a300ea2cdc0da84de81472cdc3099081112600e405180bc80ab2cdc02a40f5897a301a01fcb370b9e465c03581470d02004419e8313081a02fc07a90f9007d06d604f800d0baa136a05ecb370072137a051c14f206a02f41174091836a087a035c6630cca028c59b806b09be2bdc270809107d101ae0f2866500d6051c09c84a907a107963119116836b12cc10e40cf836a05ca055c173235a1e9a051c607093a01ae106806b03e6199433182bd158501ae34086630cc22cdc17686a50146169c22f80031fae02ac15789b106e20c54175806b12c902ae3318665166e0bb434086a50cc2))) (q (q (ReplayFast.packedGroup 6 0x26cc45f81b3152101ce303803f00d601cc24b8079094228f203cc497057e033c4ea4073892e0c4201fc03f00d7009c035818d0c0d00fe01080790c0d00e600f8039007e12b425482a8807f00e410c801f09660a1201cc039007e018e59b805c8073005c25c863100e5007e00b8681003e053404c8b37000e1f3401c84df0b9e025c22380630c6a02442cb912d095a07ec5214091895a08ac15283ff0121026600f8093892e181a00fc017003e086404784a10519023e3408b37000e00e426f809700c605e200fc0170c6a007c039c2451365007e00b801f007f1284303401f8d022cdc00387cd0072173c26f809700c600fc4b389d1101e202c174801e807f18d41224017801a084401f807d03e61f340a58073095a26f431d80170e3e06540ad8b7280fb125c30b403f801a00fc59d821100e718ec12289d4807f12a401f406b858e0384013404d8042013202dc48f09060c22026cb3701b2011e1788006804f03540138b3700b6039c0bb804709be21ac0988af7260204dc27091070282054a023c0d5004e0e043118177026205741d18094804f02a406a804d004e01ac023808f00fa01cc14982a30126100c1ad85d7027e1d24050409381aa01340358047011e01cc14982a30cca490c013860701521a0405f826d012623441b4861b08e9024e0c5884708a2377c0c08eb080e702a404780d900d6181c34080730c05023e026806b011e446c04a408f81aa0bc4023c6fb0aa6011c090809c80e743bc8f6808f021101ae02680a908ea11dc921902108160e4491f8607256a04343e7806b1cda060c6e6406b82fe06046e0404d8152035403986af0c4601ac04c804d02ba49141d1812f033d01ce0a880e501ae02640ab815102aa03740ac815d260201cc30380a901aa1a04123812f00ca0b0c07580230d42024c04a40eb851206b45e080eb1fae0ed206ec0d5240a0374072d301059d037607288d081af026403986070152180c81781710f1a122c17f409980e6181c05480f90132466c03b806f2602180c1f882cf035d01ce05480d50d021bec20180f30eba03e406b807300de3f6408e83af027e05ac55a40d781aa1bec05480f308061d7430386810d46035c0ab8a090311035e1c587bd0c0502a6088845d251a037495c813d028602a443a90eb052502a606b91070151037622e840301aa198c9468681022e039488e813902de07ac4368b4b0226055c1d88151032605840eb80dd027e04ea0b7c7d708b904e6810845c822f1174201858f08e5044606a908108b903ae2508a3a81bb03740b7408b80063db2034c069060e022a06cc66501b1018e09e801101d6045c153836880b343bc088401d803a36f40bd8e7680830a8c09d8749027d00860e2911900b2003403281390082018c01041538f1a06d43ef4059838a085480f82f9038a446c88c815300b10716051821525960252096c4a10431028e05181c5089a04b40518124825b071432680a3025a072c3ed8fdd13fa26bc49b412d814604b40e284af112d07160368107846a0afc0f7406d80da000c08341c381c201720dcc15705ed03ae00880eb022d064e005812e802701940098192836f00bc09f41b5882e0eaa0d9c60d04d61fac1ae82c521ed026e27b81e8812b1c440da809500d606cc1c084a10a6d02561b181b505b206b415f8a970406026c33182f1012906d698b84b70e2106ce06a800d8ba60032040c5d323f50086040802080a30144010417782ee0082025c5d3009503462e980d08327064c01040fb8ba603ea0d7c27f004102de2e980b68343316c0104013802600820cec669004104562e9811482fb2044010416b86ca00820b4c2430041053e2e98692825309740104113922e0082088c5fd004104261d480208203174c0e340f784ae0082078c341004103b62e9901a81d32d2401040e7952a0082072c3490041038e089802081bf4a9401040d9a10a008206bc5f1004103562e6802080f7172c01040658b4e008202ac3e7004100360e480d504e20154032838522321184987800d045d019603580d500220cf4138807b02a6010403240d5836e008c00182d88013002409640c78eda0c2a061c0e900f902f659b8b6c814319ac14e40918cfa04a2036c0030105008601084a30122000c17280228043028403680208143181c59b805d012101b630380910142000c03680bd01fe4b745418bb70a221f6c7fe844316c240dc16840bd80da0284379406d8c0e12bc01a806c802f053400b82e904ca15942b182d50e6e1c4a050c607166e0b5c84085830072137c003868100aa1f5c17882bf057603ac04bc22f222a0fa2046c08d0045024604880bd040d02460488097001e0a44250821c812f0244064832904f9025600382e0811b02343e58166811b09d404b8167012a05741478e5902be36447d18003011a001c11880a101860e7c1d08f9b06da3e52061c103015b12bc0d140a19f462214050408d812e05740468e5902be36447d18167012a18cc16584f71d3a0e543a08c5f0dd61b3c7054097812e0562050c4131f3d025e0ae8095005b00b40d04095812e057404a409785fa3bfa04ace59050e0234097800303aa3e8c04a847d04d10256001812f000e0492046c003228a48a416c408b8966088a042c3d5079e06a201cc039000d008628b802080d30c1c10d406185fe181a02bd31700ae) (ReplayFast.packedGroup 6 0x120c02d8027051609bc40d911102c900be00f80150036000c02d8543066a038c27040158042005200fc00f000d0016002801e803b001400e402d800a015a015c0050249009e00280c6804b00140f14023800a0bda00bc00513ed00460028b64801b001462a400b800a086a004c005041d001e0038009001640840028198801700140ab815d01060564016812e8013001400382c7001209d40dc8005058e002413a8557000a1bbc04a4009800a001c16380030f960164004847908060662004c607220e034c2e440078d8600160018027000e0014026806b0536125c18440078006013430340058006013430380050592000c026803e800b000c01384a1000a001c5ea4005857a0012003c4b9163d000e00480070016000c251800f09fa07ca004c007001612bc00184fd083d001e0058007096e128c00480350459002634e8124800f002c003869d01460384011812f024d001e003800d01c20022006c00b0d3a005a004c3350046059c046881501a2036c0b94007804a0034005869d00420bd4008801b0012165427280070fe216e433c802f0f2e0384011808d059a3b12012c00b0d3a008417a8011001e002c34e825b0049003600680210529004600884af00150046008800d051500462d98070801300242958505001a0a7a004c00b000e1fc43c5800d0012094c1274007a586128c00382788013002c2dc869d096215742b285990b2a0f2400d80ef22b200240a4808702c605341fa400d8016143407087f100461e2c97682bd05f600340fa8087096203bc2cc801a801b002c070802305f600cc17e850d0fde1dec3f8878b00421a7419a800d0a560bdc01b80c100be00aa006c26f222218d432686750962277c04d82da8017002c002829b001a011c0708023026603840058005053600341788eff0102059a005c1c3022a002c01082590316089c01b8253010200ca005c2f30022008400540118072007433580350022027c01881e90636042c13d40398072001414d8021035a0ad40024039804200ec01c8b23095a003c0dd403b820e00ec31d824512e900ee0838597004204ac31e8265225605340dd800f0073008409580b68063150c19a8030803f088c24c821a8017006c00f83d50976002c12d80cd00fe3f3a00fc00b026a002c12c82210036166400f8035041e21bc3c1878708fe082c113401f801601a200ec00f03e1002e00f80cd003e00e400e800b00ea01840708fca8073007c00e8039051a12741424039803e0074254849704a9007e00f8046803b007c00e402f86f60dfc10c401d81c223d200dc01b003a08cc25081a8803b006c0178103009a003400781a3000a0a6c0ed84a90111006e00d802f00d9006e00d804d004e00f200dc00d03da001414d801b03b606c4044401b801a07b400282670b2e000c00d81450075006e01e800d03da001414d803900360ff400e4039894200e201ec039095a12845c4403b8c7644aa01cc005057a2dca017c021007207b40178003049a12bc25a8089006a268c5c882b70eea19340fc8427145a098c888403989462732017c02f0601009606680251f3500be34e802f046606ac01c82bf02d900e6056802f046603241ee402f84a200d405640298b1a085c109804e804b0214080400b87924564005401f8536001200ec233032e2a8a005c027001a00f400f8403001620f423a8641028a00741ea83cf0352165c896401f804e003401e801f020218ec01283fd0e8e01aa012c6ff0111007e013800d007a01d41ea83cf029e06a422483fd0f5a122c31d8d610fc202bc035401d907a099408080fb0c822ae200bc02105ed003e341801702b206440c79301004a00a400e8147007200bc00780ff080619ac0d387d7204204bc087801f027e15ec02281290092142c0de823108b2090201cc01d02f900be00b8159003a00bc1398065037e0dd400c402f802e0564014923f028e00bc01292b5025e0bdc0cf401d828e00bc01c82f7002e03840ac8025256a00a40c7801d22c648fc80e80c3055a11640ec82308073005c0708159004a4ad4014818f0322136c01c801d247e407496e80ed246d00e617b802f802e05640a38b37026202f40af8023003204ba00ece0b03063a7200bc01701c2007200fc1870fae056420181b7001d005e00e80170fae163c0c3930102b2003c201813f005e046400f84dd08b200ec02981c101ee02940ce401f801e134c0b4401d802e137c3eb8159001e061c09f8403005e138487790210052030c341804104e9005e00b8159004a007c8f6801d0526055c01c84df166e0bda01cc159004a007c8f6801702e9007e2708b3702b2009400b80b5052606e400e4017802e0564014931d09be2cdc96d4017a53a0564014811f02464c74012806f016201dc980801700864504195811a802f1f7439d80bb025e1be2003c4af096a0ae400782b2800b018c035804d001a001c59b82f10cca005c0c8801f000a0cd401c8815061a019a00fc04d02620e040af804b0155005e003804d001a0bc459b8017017202cc04b4017809a2cdc062804d002e0034047801f095a0aaa002c311095a0012031c06300d701ac3038073012604b2039c60700e601ac01f84970336125c001818b05020b4c1fd863b069a122c3f087db0fca1f9c3b7877b1ffa1b1c39f8185060607dc03e89df09a2106c20c84a10196)) (q (ReplayFast.packedGroup 3 0x1dbc07a82850032014c07882830f0a005200dc0050b8a086200cc00300520142005c009095e0012004c0210046004c04540058012002c002860680170074004c009006a001a004c009095a002a009c007003e004c00a805b0a86007c0018013002a016c137911102ca167431f8019034a0cd4247800101c6120c191828b0c9a006c4d782b0803701ec3f783a50ede14ac08280df050a03c407b40198026007c00a848f000244440b2848310360a2a00ac00300ca006c05380ef0342015400a866d003210e412584d701f210f409380008027000c009801b01de03a2009c02f031e000c0c88013003e069400f848f072a) (ReplayFast.packedGroup 2 0x3800f0012001c0028003000212bc25b8a3c801301740154005800e0a040048035057e002c002802d001a004407e80168017001c15f8009006a1132004c007001e0092001c00300120014005828b0c9a004c184826f066a150c8888163003641243f887ef0f32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29179 : (runProg 6 (evenMask 217) (s29179,get4 s29179 0) p29179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 45] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h28 h31 h32 h42 h47 h64 h78 h86 h87 h94 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29179 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4206 u87 87),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),Z5318,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2095 57),Z5789,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2911,(R (R Z7000 u64 64) u94 94),Z2911,Z2911⟩⟩,⟨⟨(R u1 Z180 1),Z4398,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,Z5413,Z1288,Z1288⟩,⟨Z2351,Z5864,Z2351,Z2351⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7201 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4636,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5523,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2601,Z6326,Z2601,Z2601⟩,⟨Z3489,(R Z7464 u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5216 u87 87),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u53 Z1881 53),Z5676,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2743 117),Z6742,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3737,(R (R Z7755 u94 94) u110 110),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4242 u87 87) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1108 86),Z5336,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u42 Z2162 42),Z5809,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z2937 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4482,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1381,Z5446,Z1381,Z1381⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z6014 u110 110),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3244,(R Z7277 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R Z544 u79 79),Z4668,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u42 Z1726 42),(R Z5540 u103 103),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2660,(R Z6456 u94 94),Z2660,Z2660⟩,⟨Z3543,(R (R Z7530 u64 64) u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u1 Z828 1),(R Z5249 u87 87),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1942,Z5692,Z1942,Z1942⟩,⟨(R u117 Z2780 117),Z6876,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3787,(R (R Z7792 u31 31) u110 110),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4300,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1141,(R Z5367 u103 103),Z1141,Z1141⟩,⟨Z2239,Z5826,Z2239,Z2239⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7109 u31 31),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4524 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u28 Z1410 28),Z5473,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u47 Z2458 47),(R Z6100 u64 64),(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7361 u64 64) u94 94),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4705,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1799,Z5566,Z1799,Z1799⟩,⟨Z2684,(R (R Z6568 u64 64) u94 94),Z2684,Z2684⟩,⟨Z3620,(R Z7646 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u86 Z897 86),(R (R Z5267 u87 87) u103 103),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u47 Z1986 47),(R Z5718 u103 103),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2818 53),Z6912,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3833,Z7825,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4360 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5395,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5842,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z3036 121),(R Z7162 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z384,Z4599,Z384,Z384⟩,⟨(R Z1498 u94 94),(R Z5491 u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6218 u110 110),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3380,Z7428,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z683 78),(R Z5193 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1837 4),Z5583,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2723 53),(R Z6673 u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3684,(R Z7681 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R Z966 u87 87),(R Z5298 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2056,(R Z5737 u103 103),Z2056,Z2056⟩,⟨(R Z2884 u64 64),(R Z6942 u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4218 u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1036 53),Z5322,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 Z2126 121),(R Z5793 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),(R Z7007 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4410 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u28 Z1302 28),Z5417,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u42 Z2359 42),Z5868,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R Z3179 u64 64),(R Z7237 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4640 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1680,Z5527,Z1680,Z1680⟩,⟨Z2608,(R Z6346 u64 64),Z2608,Z2608⟩,⟨Z3496,(R Z7475 u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5223 u87 87),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u117 Z1903 117),Z5680,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),Z6812,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3754,(R (R Z7762 u64 64) u94 94),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4252 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1121 86),(R Z5352 u103 103),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2198,(R Z5814 u124 124),Z2198,Z2198⟩,⟨(R u121 Z2943 121),Z7070,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z289 15),Z4492,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1387,Z5450,Z1387,Z1387⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6046,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3259,(R Z7286 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z551 4),Z4680,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1744,Z5554,Z1744,Z1744⟩,⟨Z2665,(R Z6478 u110 110),Z2665,Z2665⟩,⟨Z3560,(R Z7568 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u65 Z845 65),(R Z5254 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1949,Z5696,Z1949,Z1949⟩,⟨(R u117 Z2784 117),(R Z6883 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3803,Z7801,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4308,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1153 u31 31),(R Z5371 u103 103),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u42 Z2243 42),Z5830,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7131 u94 94),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4538 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1447,Z5477,Z1447,Z1447⟩,⟨Z2465,Z6118,Z2465,Z2465⟩,⟨Z3339,(R (R Z7394 u64 64) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z613 15),(R Z4710 u124 124),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1815,Z5570,Z1815,Z1815⟩,⟨Z2698,Z6610,Z2698,Z2698⟩,⟨Z3639,(R (R Z7651 u64 64) u94 94),Z3639,Z3639⟩⟩,⟨⟨Z905,(R (R Z5282 u87 87) u124 124),Z905,Z905⟩,⟨Z2030,(R Z5723 u103 103),Z2030,Z2030⟩,⟨(R u53 Z2822 53),Z6917,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3841,Z7835,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4374,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1253 57),(R Z5400 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2295,Z5848,Z2295,Z2295⟩,⟨(R u121 Z3040 121),Z7173,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4608,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1507,Z5495,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6246,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3415,(R (R Z7444 u31 31) u94 94),Z3415,Z3415⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z5201 u87 87),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u68 Z1853 68),(R Z5654 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R Z6694 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3696,(R (R Z7735 u31 31) u94 94),Z3696,Z3696⟩⟩,⟨⟨Z970,(R Z5302 u87 87),Z970,Z970⟩,⟨Z2071,(R Z5741 u103 103),Z2071,Z2071⟩,⟨Z2895,(R Z6958 u64 64),Z2895,Z2895⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4224 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1044 u22 22),Z5326,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2147 42),Z5797,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2928 57),(R Z7018 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4417,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5424,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u47 Z2402 47),(R Z5872 u124 124),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3184 u64 64),(R Z7255 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z493,Z4651,Z493,Z493⟩,⟨(R u65 Z1698 65),Z5531,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z6410 u94 94),Z2613,Z2613⟩,⟨Z3505,(R Z7482 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z799 78),(R Z5228 u87 87),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u117 Z1917 117),(R Z5684 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),(R (R Z6855 u31 31) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3763,(R Z7771 u31 31),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,Z4266,Z35,Z35⟩,⟨(R (R u86 Z1126 86) u94 94),Z5358,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2223,Z5818,Z2223,Z2223⟩,⟨(R u57 Z2947 57),Z7077,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4502 u124 124),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1391 u92 92),(R Z5455 u103 103),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u47 Z2418 47),Z6074,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3292,Z7302,Z3292,Z3292⟩⟩,⟨⟨(R u28 (R u4 Z560 4) 28),Z4686,(R u28 (R u4 Z560 4) 28),(R u28 (R u4 Z560 4) 28)⟩,⟨(R Z1763 u106 106),Z5558,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2671,(R (R Z6533 u31 31) u94 94),Z2671,Z2671⟩,⟨Z3593,(R (R Z7596 u64 64) u94 94),Z3593,Z3593⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5259 u87 87) u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1972 u110 110),Z5701,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6895,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3823,(R Z7811 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4322,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1190 32),(R Z5387 u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u42 Z2254 42),Z5834,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3002 57),(R (R Z7136 u64 64) u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4543 u103 103) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1470 u31 31),Z5482,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2480 u64 64),Z6150,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3353,(R Z7407 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z632 78),Z4718,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u4 Z1822 4),(R Z5574 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2713 u124 124),Z6630,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3647,Z7662,Z3647,Z3647⟩⟩,⟨⟨Z935,(R Z5287 u87 87),Z935,Z935⟩,⟨Z2040,(R Z5727 u103 103),Z2040,Z2040⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z6931 u64 64),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,⟨Z3860,(R (R Z7845 u64 64) u110 110),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4380 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1268 121),Z5404,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2339,(R Z5854 u124 124),Z2339,Z2339⟩,⟨(R u28 Z3062 28),(R Z7187 u64 64),(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩,⟨⟨(R u65 Z415 65),Z4621,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5500 u124 124),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6278 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,(R Z7451 u94 94),Z3424,Z3424⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5205 u87 87) u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1860 68),(R Z5658 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),Z6713,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3712,(R Z7742 u94 94),Z3712,Z3712⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5307 u87 87) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2078 u103 103),(R Z5745 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2903,(R Z6972 u94 94),Z2903,Z2903⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4234 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),Z5332,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u42 Z2157 42),Z5801,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2932 121),(R Z7023 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z228,(R Z4472 u103 103),Z228,Z228⟩,⟨(R (R Z1340 u92 92) u94 94),Z5429,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u47 Z2406 47),Z5982,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R (R Z3208 u94 94) u110 110),(R (R Z7261 u31 31) u110 110),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z529,Z4660,Z529,Z529⟩,⟨Z1712,(R Z5536 u103 103),Z1712,Z1712⟩,⟨Z2646,(R Z6434 u110 110),Z2646,Z2646⟩,⟨Z3538,(R Z7502 u94 94),Z3538,Z3538⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5232 u87 87) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1926,Z5688,Z1926,Z1926⟩,⟨(R u53 Z2756 53),Z6869,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,(R (R Z7783 u31 31) u110 110),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4286,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1132,Z5362,Z1132,Z1132⟩,⟨Z2235,Z5822,Z2235,Z2235⟩,⟨(R u57 Z2951 57),Z7088,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4512,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5460 u103 103),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u47 Z2422 47),Z6094,(R u47 Z2422 47),(R u47 Z2422 47)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7334 u31 31),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4696,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1782,Z5562,Z1782,Z1782⟩,⟨Z2679,(R Z6550 u94 94),Z2679,Z2679⟩,⟨Z3601,(R Z7632 u64 64),Z3601,Z3601⟩⟩,⟨⟨(R u86 Z891 86),(R (R Z5263 u87 87) u103 103),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R Z1976 u110 110),(R Z5705 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2808 53),Z6905,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3829,(R Z7819 u110 110),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4346,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1202 32),Z5391,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2273,Z5838,Z2273,Z2273⟩,⟨(R u57 Z3012 57),(R (R Z7144 u31 31) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4552 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1485,Z5486,Z1485,Z1485⟩,⟨Z2500,(R Z6194 u94 94),Z2500,Z2500⟩,⟨Z3372,(R Z7422 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z644,(R Z4726 u124 124),Z644,Z644⟩,⟨(R u4 Z1831 4),Z5579,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2717 u124 124),Z6654,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3674,Z7673,Z3674,Z3674⟩⟩,⟨⟨Z945,(R Z5291 u87 87),Z945,Z945⟩,⟨Z2050,(R Z5731 u103 103),Z2050,Z2050⟩,⟨Z2878,Z6938,Z2878,Z2878⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4392,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1276 121),Z5408,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2346 u110 110),Z5859,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7194,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4626,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5506 u124 124),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2581,(R Z6310 u94 94),Z2581,Z2581⟩,⟨Z3460,(R Z7456 u31 31),Z3460,Z3460⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5210 u87 87),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1871,Z5672,Z1871,Z1871⟩,⟨(R u117 Z2739 117),Z6726,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3729,(R Z7749 u94 94),Z3729,Z3729⟩⟩,⟨⟨(R u28 (R u4 Z990 4) 28),(R Z5312 u87 87),(R u28 (R u4 Z990 4) 28),(R u28 (R u4 Z990 4) 28)⟩,⟨Z2082,(R Z5749 u103 103),Z2082,Z2082⟩,⟨Z2907,(R Z6981 u64 64),Z2907,Z2907⟩,(R Z4190 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4208 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),Z5319,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2121 121),Z5790,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),(R Z7001 u31 31),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4400,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u28 Z1291 28),Z5414,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u42 Z2353 42),Z5865,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z436,(R Z4637 u124 124),Z436,Z436⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5524,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2602,Z6330,Z2602,Z2602⟩,⟨Z3491,Z7466,Z3491,Z3491⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5217 u87 87),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u53 Z1885 53),(R Z5677 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),Z6743,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3738,(R Z7757 u94 94),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4244 u87 87) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1114 86),(R Z5337 u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2189,(R Z5811 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2938 121),(R Z7036 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4484,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1384,Z5447,Z1384,Z1384⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6030,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3246,(R Z7282 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z545 u79 79),Z4670,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u42 Z1729 42),(R Z5541 u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2661,Z6462,Z2661,Z2661⟩,⟨Z3550,Z7539,Z3550,Z3550⟩⟩,⟨⟨Z833,(R Z5250 u87 87),Z833,Z833⟩,⟨Z1945,Z5693,Z1945,Z1945⟩,⟨(R u117 Z2781 117),(R Z6877 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3789,(R (R (R Z7793 u31 31) u64 64) u110 110),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z88,(R Z4302 u124 124),Z88,Z88⟩,⟨(R Z1150 u31 31),(R Z5368 u103 103),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2240 u111 111),Z5827,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2977 121),(R Z7114 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4525 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5474,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u47 Z2459 47),Z6102,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3317,(R (R Z7366 u31 31) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z590 68),Z4706,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1805,Z5567,Z1805,Z1805⟩,⟨Z2690,(R Z6570 u31 31),Z2690,Z2690⟩,⟨Z3621,(R Z7647 u94 94),Z3621,Z3621⟩⟩,⟨⟨Z899,(R Z5277 u87 87),Z899,Z899⟩,⟨(R u47 Z1992 47),(R Z5720 u103 103),(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨(R u53 Z2819 53),(R Z6913 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3835,(R Z7826 u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4364,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1235,Z5396,Z1235,Z1235⟩,⟨(R (R Z2292 u106 106) u124 124),Z5843,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z3037 121),(R Z7166 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z387,Z4600,Z387,Z387⟩,⟨Z1499,Z5492,Z1499,Z1499⟩,⟨(R Z2506 u110 110),Z6226,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3382,Z7429,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z689 78),(R Z5194 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1838 4),(R Z5584 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),(R Z6674 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3689,(R (R Z7684 u64 64) u110 110),Z3689,Z3689⟩⟩,⟨⟨Z967,(R Z5299 u87 87),Z967,Z967⟩,⟨Z2067,(R Z5738 u103 103),Z2067,Z2067⟩,⟨(R Z2885 u64 64),Z6944,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4221 u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),Z5323,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2128 121),Z5794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),(R (R Z7008 u31 31) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4412 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1305,Z5419,Z1305,Z1305⟩,⟨(R u42 Z2360 42),(R Z5869 u124 124),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3180 u64 64),(R (R Z7248 u31 31) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4644,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u65 Z1689 65),Z5528,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,(R Z6362 u94 94),Z2609,Z2609⟩,⟨Z3498,(R Z7478 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5224 u87 87) u103 103),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u117 Z1905 117),Z5681,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),(R Z6819 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3756,(R (R Z7764 u94 94) u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4254,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5354,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u47 Z2207 47),(R Z5815 u124 124),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2944 121),(R Z7072 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z301 15),Z4496,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1388 u92 92),(R Z5451 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u47 Z2415 47),Z6050,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3260 u111 111),(R (R Z7289 u64 64) u110 110),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u28 (R u4 Z554 4) 28),(R Z4682 u124 124),(R u28 (R u4 Z554 4) 28),(R u28 (R u4 Z554 4) 28)⟩,⟨(R Z1760 u106 106),Z5555,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,(R Z6479 u110 110),Z2666,Z2666⟩,⟨Z3585,(R Z7574 u110 110),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5255 u87 87) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,Z5697,Z1951,Z1951⟩,⟨(R u117 Z2785 117),Z6884,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3805,(R Z7804 u110 110),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4310,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1154 u31 31),(R Z5372 u103 103),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u42 Z2245 42),Z5831,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z2999,(R Z7132 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z353 4),(R Z4540 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1453,(R Z5478 u124 124),Z1453,Z1453⟩,⟨Z2467,(R Z6130 u94 94),Z2467,Z2467⟩,⟨Z3341,(R Z7397 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z614 15),(R Z4712 u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1816 u103 103),Z5571,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2699,(R Z6614 u110 110),Z2699,Z2699⟩,⟨Z3641,(R Z7655 u31 31),Z3641,Z3641⟩⟩,⟨⟨(R u86 Z908 86),(R Z5283 u87 87),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2032,(R Z5724 u103 103),Z2032,Z2032⟩,⟨(R u117 Z2833 117),(R Z6923 u31 31),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3854,(R Z7836 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4376,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1254 57),Z5401,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u47 Z2299 47),(R Z5850 u124 124),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u121 Z3041 121),(R Z7179 u31 31),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4612 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1513 32),(R Z5496 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6262,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3417,(R Z7447 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z5202 u87 87),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u68 Z1854 68),(R Z5655 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R (R Z6697 u64 64) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3707,(R (R Z7736 u31 31) u94 94),Z3707,Z3707⟩⟩,⟨⟨(R u4 Z973 4),(R Z5303 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2073,(R Z5742 u103 103),Z2073,Z2073⟩,⟨Z2899,Z6964,Z2899,Z2899⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4228 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5328,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u42 Z2149 42),Z5798,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2929 57),Z7020,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4418,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5425,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u47 Z2403 47),Z5954,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3205 u110 110),(R (R Z7256 u64 64) u94 94),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u15 Z500 15),Z4652,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u65 Z1700 65),(R Z5533 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z6414 u31 31),Z2623,Z2623⟩,⟨Z3506,(R Z7484 u110 110),Z3506,Z3506⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5229 u87 87),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1919 u103 103),Z5685,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2753,(R Z6862 u64 64),Z2753,Z2753⟩,⟨Z3775,(R (R Z7772 u31 31) u110 110),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4270 u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5359,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2224,Z5819,Z2224,Z2224⟩,⟨(R u57 Z2948 57),(R Z7078 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4504 u124 124),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1392 u92 92),(R Z5456 u103 103),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6078,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3293,(R Z7303 u110 110),Z3293,Z3293⟩⟩,⟨⟨(R u4 Z561 4),Z4688,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1764 u106 106),Z5559,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2672,(R (R Z6534 u31 31) u94 94),Z2672,Z2672⟩,⟨Z3594,(R (R Z7604 u31 31) u64 64),Z3594,Z3594⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5260 u87 87) u103 103),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1973,(R Z5702 u124 124),Z1973,Z1973⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6900 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3826,(R (R Z7814 u64 64) u110 110),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4324,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1191 32),Z5388,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u42 Z2256 42),(R Z5835 u124 124),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3003 57),(R Z7137 u31 31),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4544 u103 103) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1471 u31 31),Z5483,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2497,(R Z6154 u110 110),Z2497,Z2497⟩,⟨Z3355,Z7409,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z633 78),Z4720,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u4 Z1825 4),Z5575,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2714 u124 124),Z6634,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3649,(R Z7663 u110 110),Z3649,Z3649⟩⟩,⟨⟨Z938,(R Z5288 u87 87),Z938,Z938⟩,⟨Z2042,(R Z5728 u103 103),Z2042,Z2042⟩,⟨Z2859,Z6934,Z2859,Z2859⟩,⟨Z3861,(R Z7848 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4386,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1270 121),(R Z5405 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2342 u110 110) u111 111),Z5855,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u28 Z3072 28),Z7190,(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨(R u65 Z418 65),Z4622,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5501,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6294,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3425,(R (R Z7452 u64 64) u94 94),Z3425,Z3425⟩⟩,⟨⟨(R u15 Z707 15),(R Z5206 u87 87),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1862 68),(R (R Z5660 u103 103) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z6718,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3713,(R Z7743 u94 94),Z3713,Z3713⟩⟩,⟨⟨(R u4 Z982 4),(R Z5308 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2079 u103 103),(R Z5746 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2904,(R Z6973 u31 31),Z2904,Z2904⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4236 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),Z5333,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u42 Z2159 42),Z5802,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2933 121),Z7025,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4477,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1341,Z5430,Z1341,Z1341⟩,⟨(R u47 Z2407 47),Z5998,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7263 u31 31),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z535,(R Z4662 u124 124),Z535,Z535⟩,⟨(R u42 Z1714 42),(R Z5537 u103 103),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2648,(R Z6445 u64 64),Z2648,Z2648⟩,⟨Z3539,(R Z7511 u64 64),Z3539,Z3539⟩⟩,⟨⟨(R u1 Z819 1),(R Z5233 u87 87),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1935,Z5689,Z1935,Z1935⟩,⟨(R u53 Z2758 53),(R Z6870 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3782,(R (R Z7786 u31 31) u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4288,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R Z5364 u103 103),Z1135,Z1135⟩,⟨(R Z2236 u111 111),Z5823,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7089,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4520 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z5461 u103 103) u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2454,(R Z6097 u64 64),Z2454,Z2454⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7342 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4698 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1787,(R Z5563 u124 124),Z1787,Z1787⟩,⟨Z2680,(R (R Z6554 u94 94) u110 110),Z2680,Z2680⟩,⟨Z3613,(R (R Z7643 u31 31) u94 94),Z3613,Z3613⟩⟩,⟨⟨Z892,(R (R Z5264 u87 87) u103 103),Z892,Z892⟩,⟨Z1978,(R Z5706 u124 124),Z1978,Z1978⟩,⟨(R u53 Z2809 53),(R Z6907 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3830,Z7821,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4354,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1205 u22 22),Z5392,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2275,Z5839,Z2275,Z2275⟩,⟨(R u57 Z3013 57),(R Z7151 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4592,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1495 u94 94),Z5488,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6202,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3373,(R Z7424 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R Z651 u79 79),(R Z4728 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1833 4),Z5580,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2718 u124 124),(R Z6658 u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3675,(R Z7674 u110 110),Z3675,Z3675⟩⟩,⟨⟨Z952,(R Z5292 u87 87),Z952,Z952⟩,⟨Z2052,(R Z5732 u103 103),Z2052,Z2052⟩,⟨(R Z2880 u64 64),Z6939,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4394,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1277 121),(R Z5409 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2347 u111 111),(R Z5860 u124 124),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7197,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4628,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5507 u124 124),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2582,(R Z6314 u31 31),Z2582,Z2582⟩,⟨Z3465,(R (R Z7457 u31 31) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R Z5211 u87 87) u103 103),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u53 Z1874 53),Z5673,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),Z6729,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3732,(R (R Z7750 u94 94) u110 110),Z3732,Z3732⟩⟩,⟨⟨(R u68 Z999 68),Z5313,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2083,(R (R Z5750 u103 103) u124 124),Z2083,Z2083⟩,⟨Z2908,(R (R Z6992 u31 31) u94 94),Z2908,Z2908⟩,(R Z4194 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4210 u87 87) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z5320,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2123 121),Z5791,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),(R Z7003 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z187 1),Z4406,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u28 Z1299 28),(R Z5415 u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u42 Z2354 42),(R Z5866 u124 124),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7228 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z440,(R Z4638 u124 124),Z440,Z440⟩,⟨Z1659,Z5525,Z1659,Z1659⟩,⟨Z2606,(R Z6334 u110 110),Z2606,Z2606⟩,⟨Z3493,Z7468,Z3493,Z3493⟩⟩,⟨⟨(R (R u15 Z726 15) u31 31),(R (R Z5219 u87 87) u124 124),(R (R u15 Z726 15) u31 31),(R (R u15 Z726 15) u31 31)⟩,⟨(R u53 Z1888 53),Z5678,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2745 117),Z6746,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3739,(R (R Z7758 u64 64) u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4246 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1115 86),Z5338,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u47 Z2194 47),Z5812,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2940 121),Z7038,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4488,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1385,Z5448,Z1385,Z1385⟩,⟨(R u47 Z2412 47),Z6034,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3255,(R Z7283 u110 110),Z3255,Z3255⟩⟩,⟨⟨Z546,Z4672,Z546,Z546⟩,⟨Z1735,Z5551,Z1735,Z1735⟩,⟨Z2662,Z6474,Z2662,Z2662⟩,⟨Z3553,(R Z7548 u110 110),Z3553,Z3553⟩⟩,⟨⟨(R u65 Z840 65),(R Z5251 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1947,Z5694,Z1947,Z1947⟩,⟨(R u117 Z2782 117),(R Z6879 u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3799,(R (R Z7796 u31 31) u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4303 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1151 u31 31),(R Z5369 u103 103),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2241 u111 111),Z5828,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2979 121),(R Z7117 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4528 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5475,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u47 Z2461 47),Z6110,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3331,(R (R Z7369 u31 31) u64 64),Z3331,Z3331⟩⟩,⟨⟨Z599,Z4707,Z599,Z599⟩,⟨(R Z1813 u103 103),Z5568,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2693,Z6602,Z2693,Z2693⟩,⟨Z3633,(R (R Z7648 u94 94) u110 110),Z3633,Z3633⟩⟩,⟨⟨(R u86 Z901 86),(R Z5278 u87 87),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u47 Z1995 47),(R Z5721 u103 103),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2820 53),Z6915,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3837,(R (R Z7829 u64 64) u110 110),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4366,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1242 57),Z5397,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2293 u124 124),Z5845,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3038 121),(R (R Z7169 u64 64) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4604,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1501 32),Z5493,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6234,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,(R Z7430 u110 110),Z3412,Z3412⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5199 u87 87),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u68 Z1848 68),(R Z5585 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z6682,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3690,(R Z7687 u64 64),Z3690,Z3690⟩⟩,⟨⟨(R Z968 u87 87),(R (R Z5300 u87 87) u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2068,(R Z5739 u103 103),Z2068,Z2068⟩,⟨Z2893,(R Z6945 u64 64),Z2893,Z2893⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4222 u87 87),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1039 53),(R Z5324 u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2131 u106 106),Z5795,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2922 57),(R Z7015 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4414,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1334,Z5422,Z1334,Z1334⟩,⟨Z2362,(R Z5870 u124 124),Z2362,Z2362⟩,⟨(R Z3181 u64 64),(R Z7250 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4646,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u65 Z1692 65),(R Z5529 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6370,Z2610,Z2610⟩,⟨Z3501,(R Z7479 u110 110),Z3501,Z3501⟩⟩,⟨⟨(R u32 Z778 32),(R Z5226 u87 87),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u117 Z1907 117),Z5682,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),(R Z6828 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3761,(R (R (R Z7765 u64 64) u94 94) u110 110),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4258,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5355,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2213,Z5816,Z2213,Z2213⟩,⟨(R u121 Z2945 121),Z7074,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z304,Z4498,Z304,Z304⟩,⟨(R Z1389 u92 92),Z5452,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6054,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨(R Z3261 u111 111),(R Z7292 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4683 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1761,(R Z5556 u124 124),Z1761,Z1761⟩,⟨Z2667,(R Z6490 u64 64),Z2667,Z2667⟩,⟨Z3589,(R Z7577 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z859,(R Z5256 u87 87),Z859,Z859⟩,⟨Z1962,Z5698,Z1962,Z1962⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6886,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3806,Z7806,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4312,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1155 u31 31),Z5382,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u42 Z2246 42),(R Z5832 u124 124),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u57 Z3000 57),(R (R Z7133 u94 94) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4541 u103 103) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1455,Z5479,Z1455,Z1455⟩,⟨Z2469,Z6138,Z2469,Z2469⟩,⟨Z3351,(R Z7401 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z615 15),Z4714,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1817 u103 103),Z5572,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2704,Z6622,Z2704,Z2704⟩,⟨Z3642,(R (R Z7656 u31 31) u110 110),Z3642,Z3642⟩⟩,⟨⟨Z914,(R Z5285 u87 87),Z914,Z914⟩,⟨Z2033,(R Z5725 u103 103),Z2033,Z2033⟩,⟨(R u117 Z2834 117),Z6927,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3858,(R Z7838 u110 110),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4378 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1256,Z5402,Z1256,Z1256⟩,⟨(R u47 Z2310 47),(R Z5851 u124 124),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3060,Z7183,Z3060,Z3060⟩⟩,⟨⟨(R u1 Z401 1),Z4616,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5497,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6270,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3418,(R Z7448 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z5203 u87 87),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u68 Z1857 68),(R Z5656 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),(R (R Z6698 u64 64) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3708,(R (R (R Z7737 u31 31) u94 94) u110 110),Z3708,Z3708⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5304 u87 87) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2076,(R Z5743 u103 103),Z2076,Z2076⟩,⟨Z2901,(R Z6967 u110 110),Z2901,Z2901⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4230 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5329 u103 103),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u42 Z2151 42),(R Z5799 u124 124),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2930 121),(R Z7021 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4419,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1338 u92 92),Z5427,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u47 Z2404 47),Z5962,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3206 u94 94),(R Z7257 u31 31),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u15 Z506 15),Z4656,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u65 Z1703 65),(R Z5534 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6418,Z2634,Z2634⟩,⟨Z3517,(R (R Z7485 u64 64) u110 110),Z3517,Z3517⟩⟩,⟨⟨Z811,(R Z5230 u87 87),Z811,Z811⟩,⟨Z1924,Z5686,Z1924,Z1924⟩,⟨(R u53 Z2754 53),Z6863,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,(R (R Z7775 u31 31) u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4278,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5360 u124 124),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2225,(R Z5820 u124 124),Z2225,Z2225⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7080,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4508,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5457 u103 103),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6082,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3298,(R Z7306 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u28 (R u4 Z563 4) 28),Z4690,(R u28 (R u4 Z563 4) 28),(R u28 (R u4 Z563 4) 28)⟩,⟨Z1765,Z5560,Z1765,Z1765⟩,⟨Z2677,(R (R Z6535 u31 31) u94 94),Z2677,Z2677⟩,⟨Z3595,(R Z7617 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z888,(R (R Z5261 u87 87) u103 103),Z888,Z888⟩,⟨(R Z1974 u110 110),Z5703,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2806,Z6901,Z2806,Z2806⟩,⟨Z3827,(R Z7817 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4338,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1192,Z5389,Z1192,Z1192⟩,⟨(R u42 Z2258 42),(R Z5836 u124 124),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3010 57),(R Z7140 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4548 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1472,Z5484,Z1472,Z1472⟩,⟨Z2498,Z6162,Z2498,Z2498⟩,⟨Z3357,(R Z7410 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z634 78),(R Z4722 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u4 Z1827 4),Z5576,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,(R Z6638 u110 110),Z2715,Z2715⟩,⟨Z3651,(R Z7666 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z941,(R (R Z5289 u87 87) u124 124),Z941,Z941⟩,⟨Z2044,(R (R Z5729 u103 103) u124 124),Z2044,Z2044⟩,⟨Z2865,(R Z6936 u94 94),Z2865,Z2865⟩,⟨Z3862,(R (R Z7851 u64 64) u110 110),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4388,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),Z5406,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2344 u110 110) u111 111),Z5856,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R Z3073 u64 64),(R Z7192 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4623,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5504,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2560,Z6298,Z2560,Z2560⟩,⟨Z3427,(R Z7453 u31 31),Z3427,Z3427⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z5207 u87 87),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u68 Z1863 68),(R Z5661 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),Z6719,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3719,(R (R Z7744 u94 94) u110 110),Z3719,Z3719⟩⟩,⟨⟨(R u28 (R u4 Z984 4) 28),(R (R Z5310 u87 87) u124 124),(R u28 (R u4 Z984 4) 28),(R u28 (R u4 Z984 4) 28)⟩,⟨(R Z2080 u103 103),(R (R Z5747 u103 103) u124 124),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2905,Z6976,Z2905,Z2905⟩,(R Z3906 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4238 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1103 86),Z5334,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u42 Z2160 42),(R Z5804 u124 124),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2934 121),(R Z7026 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4479,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u28 Z1349 28),(R Z5443 u103 103),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6006,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3211,(R (R Z7264 u31 31) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z540 u79 79),(R Z4664 u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u42 Z1717 42),(R Z5538 u103 103),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2649,(R Z6447 u64 64),Z2649,Z2649⟩,⟨Z3540,(R Z7525 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u1 Z823 1),(R Z5234 u87 87),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1937,(R Z5690 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2759 53),Z6872,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3784,(R (R Z7787 u31 31) u110 110),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4290,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1136,(R Z5365 u103 103),Z1136,Z1136⟩,⟨(R Z2237 u111 111),Z5824,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2953 57),(R Z7094 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4522 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5462 u103 103),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u47 Z2455 47),(R Z6098 u64 64),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨(R Z3314 u96 96),(R (R Z7358 u94 94) u110 110),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4700 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1788,Z5564,Z1788,Z1788⟩,⟨Z2681,(R Z6562 u94 94),Z2681,Z2681⟩,⟨Z3615,(R Z7644 u94 94),Z3615,Z3615⟩⟩,⟨⟨Z894,(R (R (R Z5265 u87 87) u103 103) u124 124),Z894,Z894⟩,⟨(R u47 Z1982 47),Z5707,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2810 53),(R Z6908 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3831,(R Z7822 u64 64),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4357 u124 124),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1221 86),Z5393,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5840 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3014 57),Z7158,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4594,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1496 u94 94),Z5489,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6206,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3375,(R Z7425 u31 31),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z679 78),Z4730,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u4 Z1834 4),(R Z5581 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),Z6666,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3677,(R Z7677 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z958,(R (R Z5295 u87 87) u124 124),Z958,Z958⟩,⟨Z2053,(R (R Z5735 u103 103) u124 124),Z2053,Z2053⟩,⟨(R Z2881 u64 64),Z6940,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3874⟩⟩,⟨⟨⟨Z175,Z4395,Z175,Z175⟩,⟨(R u121 Z1279 121),Z5410,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2349 42),(R Z5861 u124 124),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7198 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4632,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5508,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2585,Z6318,Z2585,Z2585⟩,⟨Z3483,(R Z7459 u31 31),Z3483,Z3483⟩⟩,⟨⟨(R u15 Z716 15),(R Z5213 u87 87),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u53 Z1877 53),Z5674,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2741 117),Z6735,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3733,(R (R Z7753 u64 64) u94 94),Z3733,Z3733⟩⟩,⟨⟨(R u68 Z1002 68),Z5315,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z5751 u103 103) u124 124),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2909,(R Z6993 u94 94),Z2909,Z2909⟩,(R Z4199 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4211 u87 87) u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5321,Z1023,Z1023⟩,⟨(R u121 Z2125 121),Z5792,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2918 57),(R (R Z7005 u31 31) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4408,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u28 Z1300 28),(R Z5416 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2356,(R Z5867 u124 124),Z2356,Z2356⟩,⟨Z3158,(R Z7234 u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u42 Z456 42),(R Z4639 u124 124),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u1 Z1663 1),Z5526,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6342,Z2607,Z2607⟩,⟨Z3495,Z7474,Z3495,Z3495⟩⟩,⟨⟨Z758,(R Z5220 u87 87),Z758,Z758⟩,⟨(R u53 Z1891 53),Z5679,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2747 117),(R Z6792 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3741,(R (R Z7759 u94 94) u110 110),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4248 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1118 86),Z5339,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u47 Z2196 47),Z5813,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2942 121),Z7068,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4490,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1386,Z5449,Z1386,Z1386⟩,⟨(R u47 Z2413 47),Z6042,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R Z3258 u111 111),Z7285,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u4 Z548 4),Z4676,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1741,Z5552,Z1741,Z1741⟩,⟨Z2663,(R Z6477 u110 110),Z2663,Z2663⟩,⟨Z3559,(R Z7562 u110 110),Z3559,Z3559⟩⟩,⟨⟨(R u65 Z843 65),(R Z5253 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1948,(R Z5695 u124 124),Z1948,Z1948⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6880 u64 64) u110 110),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3801,Z7797,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4306,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1152,(R (R Z5370 u103 103) u124 124),Z1152,Z1152⟩,⟨Z2242,(R Z5829 u124 124),Z2242,Z2242⟩,⟨(R u121 Z2981 121),(R Z7129 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4536 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u28 Z1418 28),Z5476,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u47 Z2463 47),Z6114,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3337,(R Z7387 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z612 15),Z4708,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1814 u103 103),(R Z5569 u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2696,Z6606,Z2696,Z2696⟩,⟨Z3637,(R Z7650 u94 94),Z3637,Z3637⟩⟩,⟨⟨(R u86 Z903 86),(R Z5281 u87 87),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2000,(R (R Z5722 u103 103) u124 124),Z2000,Z2000⟩,⟨(R u53 Z2821 53),(R Z6916 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3840,(R Z7833 u110 110),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4368,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1248 57),Z5399,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5847 u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z3039 121),(R Z7172 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4606,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1504 32),Z5494,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6245,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,(R Z7433 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5200 u87 87),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u68 Z1851 68),Z5586,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),(R Z6686 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3691,(R (R Z7733 u31 31) u94 94),Z3691,Z3691⟩⟩,⟨⟨(R Z969 u87 87),(R Z5301 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2070,(R (R Z5740 u103 103) u124 124),Z2070,Z2070⟩,⟨Z2894,Z6957,Z2894,Z2894⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4223 u87 87),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1041 53),Z5325,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u42 Z2137 42),Z5796,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u57 Z2927 57),Z7017,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4416,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1335 u92 92) u94 94),Z5423,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R u42 Z2365 42),Z5871,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3183,(R Z7252 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R Z490 u106 106),Z4648,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u65 Z1694 65),Z5530,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6382,Z2611,Z2611⟩,⟨Z3503,Z7481,Z3503,Z3503⟩⟩,⟨⟨(R u78 Z797 78),(R Z5227 u87 87),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u117 Z1914 117),Z5683,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),(R (R Z6847 u64 64) u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3762,(R (R Z7768 u64 64) u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4260,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1125 86),Z5356,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2219,Z5817,Z2219,Z2219⟩,⟨Z2946,Z7076,Z2946,Z2946⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4500,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1390 u92 92),Z5453,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6070,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨(R Z3263 u111 111),(R Z7298 u31 31),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4684 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1762 u106 106),Z5557,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2668,(R Z6492 u64 64),Z2668,Z2668⟩,⟨Z3591,(R (R Z7593 u94 94) u110 110),Z3591,Z3591⟩⟩,⟨⟨Z864,(R Z5257 u87 87),Z864,Z864⟩,⟨(R Z1971 u110 110),(R Z5699 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2787 117),Z6894,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3809,(R Z7807 u64 64),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4314,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1182,Z5383,Z1182,Z1182⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨(R u57 Z3001 57),(R Z7135 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4542 u103 103) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1469 u31 31),Z5481,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2472,Z6142,Z2472,Z2472⟩,⟨Z3352,Z7403,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z631 78),Z4716,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1818,Z5573,Z1818,Z1818⟩,⟨Z2705,(R Z6626 u64 64),Z2705,Z2705⟩,⟨Z3645,(R (R Z7659 u31 31) u64 64),Z3645,Z3645⟩⟩,⟨⟨Z917,(R Z5286 u87 87),Z917,Z917⟩,⟨Z2038,(R Z5726 u103 103),Z2038,Z2038⟩,⟨(R u117 Z2843 117),(R Z6928 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3859,(R (R Z7839 u64 64) u110 110),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4379 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1265 121),Z5403,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2320,Z5852,Z2320,Z2320⟩,⟨(R u28 Z3061 28),(R Z7184 u110 110),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R u1 Z404 1),Z4620,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1592,Z5498,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6274,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,(R (R Z7449 u94 94) u110 110),Z3422,Z3422⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z5204 u87 87),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u68 Z1859 68),(R Z5657 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R Z6710 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3710,(R (R (R Z7740 u31 31) u64 64) u94 94),Z3710,Z3710⟩⟩,⟨⟨(R u28 (R u4 Z978 4) 28),(R Z5306 u87 87),(R u28 (R u4 Z978 4) 28),(R u28 (R u4 Z978 4) 28)⟩,⟨(R Z2077 u103 103),(R (R Z5744 u103 103) u124 124),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2902,(R Z6970 u64 64),Z2902,Z2902⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4232 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5331,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u42 Z2154 42),Z5800,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2931 121),Z7022,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z225,Z4420,Z225,Z225⟩,⟨(R Z1339 u94 94),(R Z5428 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z5966,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7259 u31 31),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z517,Z4658,Z517,Z517⟩,⟨Z1706,(R Z5535 u103 103),Z1706,Z1706⟩,⟨Z2635,Z6430,Z2635,Z2635⟩,⟨Z3536,(R Z7488 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u1 Z814 1),(R Z5231 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,Z5687,Z1925,Z1925⟩,⟨(R u53 Z2755 53),Z6864,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3778,(R (R Z7781 u31 31) u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4282,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1130,Z5361,Z1130,Z1130⟩,⟨Z2230,Z5821,Z2230,Z2230⟩,⟨(R u57 Z2950 57),Z7087,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z334,Z4510,Z334,Z334⟩,⟨(R u28 Z1398 28),(R Z5458 u103 103),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z6086 u110 110),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3304,(R Z7333 u94 94),Z3304,Z3304⟩⟩,⟨⟨(R u28 (R u4 Z566 4) 28),Z4692,(R u28 (R u4 Z566 4) 28),(R u28 (R u4 Z566 4) 28)⟩,⟨Z1771,Z5561,Z1771,Z1771⟩,⟨Z2678,(R Z6538 u94 94),Z2678,Z2678⟩,⟨Z3596,(R (R Z7629 u64 64) u110 110),Z3596,Z3596⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z5262 u87 87) u103 103),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z1975 u110 110),Z5704,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2807 53),Z6902,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3828,Z7818,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4340,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1200 32),Z5390,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2267,Z5837,Z2267,Z2267⟩,⟨(R u57 Z3011 57),(R (R Z7141 u31 31) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4550 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1473 u31 31),(R Z5485 u124 124),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2499,Z6174,Z2499,Z2499⟩,⟨Z3359,Z7411,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z635 78),(R Z4724 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u4 Z1828 4),Z5577,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u124 124),Z6646,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3671,(R Z7672 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z942,(R Z5290 u87 87),Z942,Z942⟩,⟨Z2046,(R Z5730 u103 103),Z2046,Z2046⟩,⟨Z2866,(R Z6937 u31 31),Z2866,Z2866⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4390,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1274 121),Z5407,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2345 u110 110) u111 111),Z5858,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7193 u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4624,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5505,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2576,Z6302,Z2576,Z2576⟩,⟨Z3430,(R Z7455 u31 31),Z3430,Z3430⟩⟩,⟨⟨(R u15 Z710 15),(R Z5208 u87 87),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1864 68),(R Z5662 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),Z6724,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3727,(R (R Z7747 u64 64) u94 94),Z3727,Z3727⟩⟩,⟨⟨(R u28 (R u4 Z987 4) 28),(R (R Z5311 u87 87) u124 124),(R u28 (R u4 Z987 4) 28),(R u28 (R u4 Z987 4) 28)⟩,⟨(R Z2081 u103 103),(R Z5748 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2906,(R Z6978 u110 110),Z2906,Z2906⟩,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4240 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1105 86),Z5335,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u42 Z2161 42),(R Z5808 u124 124),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2936 121),(R Z7030 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4480,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1379,Z5445,Z1379,Z1379⟩,⟨(R u47 Z2409 47),Z6010,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7274 u110 110),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4666,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u42 Z1723 42),(R (R Z5539 u103 103) u124 124),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2659,(R Z6454 u94 94),Z2659,Z2659⟩,⟨Z3542,(R Z7526 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5247 u87 87) u103 103),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1939,Z5691,Z1939,Z1939⟩,⟨(R u53 Z2761 53),(R Z6873 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3786,(R (R Z7790 u31 31) u64 64),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4294,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1139,(R Z5366 u103 103),Z1139,Z1139⟩,⟨(R Z2238 u111 111),(R Z5825 u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7108 u94 94),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4523 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5463 u103 103),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u47 Z2456 47),(R Z6099 u64 64),(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7360 u94 94),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4704,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1789,Z5565,Z1789,Z1789⟩,⟨Z2683,(R (R Z6566 u64 64) u94 94),Z2683,Z2683⟩,⟨Z3619,(R Z7645 u94 94),Z3619,Z3619⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z5266 u87 87) u103 103),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1984,(R Z5717 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2817 53),Z6909,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3832,(R Z7823 u110 110),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4358 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1224 86),(R Z5394 u124 124),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2290 u106 106),Z5841,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3015 57),Z7161,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4596,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1497 u94 94),Z5490,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6214,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3376,Z7426,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z680 78),Z4732,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1836 4),Z5582,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),(R Z6670 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3680,(R Z7678 u110 110),Z3680,Z3680⟩⟩,⟨⟨(R Z964 u87 87),(R Z5296 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2055,(R Z5736 u103 103),Z2055,Z2055⟩,⟨(R Z2883 u64 64),Z6941,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4396,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R Z5412 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2350,Z5862,Z2350,Z2350⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7200,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4634,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1620 32),(R Z5521 u103 103),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2600,Z6322,Z2600,Z2600⟩,⟨Z3488,(R (R Z7460 u31 31) u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z5214 u87 87),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u53 Z1879 53),Z5675,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z6740,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3735,(R Z7754 u94 94),Z3735,Z3735⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5316 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5752 u103 103),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2910,(R Z6999 u94 94),Z2910,Z2910⟩,(R Z4200 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29179 ok29179)
