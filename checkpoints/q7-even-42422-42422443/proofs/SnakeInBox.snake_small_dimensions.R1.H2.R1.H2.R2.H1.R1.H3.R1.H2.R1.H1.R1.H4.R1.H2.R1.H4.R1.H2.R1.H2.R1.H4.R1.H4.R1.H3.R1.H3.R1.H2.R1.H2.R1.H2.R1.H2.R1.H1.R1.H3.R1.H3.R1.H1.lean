import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s39817 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 8412553062806469427246) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 1022431474018287628) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 828752502127525924) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 131953275027600) (lf 9371864822732938641460) (lf 131953275027600) (lf 131953275027600)) (node (lf 1728595) (lf 1022424878693253158) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 1153024869706203172) (lf 974931) (lf 974931))) (node (node (lf 5838659603) (lf 100064484294710) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925142) (lf 9298194941127789690934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 17181925592) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007675) (lf 8191345261806441168952) (lf 1007675) (lf 1007675))) (node (node (lf 6375563287) (lf 981902375571374166) (lf 6375563287) (lf 6375563287)) (node (lf 21475328056) (lf 9371981929517390020684) (lf 21475328056) (lf 21475328056)) (node (lf 130307497435301) (lf 828750302298963988) (lf 130307497435301) (lf 130307497435301)) (lf 3162383))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 3288686629) (lf 1135002771931168814) (lf 3288686629) (lf 3288686629)) (node (lf 100344827939109294114947084) (lf 124809066479636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484301) (lf 846777895753318456) (lf 16980484301) (lf 16980484301))) (node (node (lf 96216999387275) (lf 819750798618968110) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550824099) (lf 9371927873127721943092) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 1022424879901212728) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056403) (lf 140751985229862) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 1144014369970962486) (lf 12416393367) (lf 12416393367)) (node (lf 101717040857240) (lf 1035930175722389562) (lf 101717040857240) (lf 101717040857240)) (node (lf 6241820749) (lf 999887087602483212) (lf 6241820749) (lf 6241820749)) (node (lf 141304224653501) (lf 140751985410108) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013887651) (lf 1135026961925505114) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 1144039658134208596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 1044953870738718740) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260709))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 11142328842320922066958) (lf 8855473078959908634670) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14027415751) (lf 124805711134758) (lf 14027415751) (lf 14027415751)) (node (lf 17114718383) (lf 17181425824) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 1135002772669693998) (lf 11879456909) (lf 11879456909)) (node (lf 134702859493557) (lf 8855274924974350483510) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610110881943) (lf 118759873077308) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 1153024870511509552) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550627467) (lf 112159112200268) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 8855464078357723643962) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 1153029266142167052) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358887615) (lf 1044953873959944260) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 56628540203047) (lf 1144040758115811430) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504384708614) (lf 9298239994716249522262) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388489) (lf 855780696290361366) (lf 132506789388489) (lf 132506789388489)) (lf 3391797))) (node (node (node (lf 1384581) (lf 3391859) (lf 1384581) (lf 1384581)) (node (lf 8781442908838841073806) (lf 7527109350565335220276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065127054) (lf 1022413883442593828) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057660081) (lf 140752253616220) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161207443) (lf 1035926879268028468) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 8043744286519220420662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564376776) (lf 140752723673156) (lf 14564376776) (lf 14564376776)) (node (lf 17114783975) (lf 7231970454783723536440) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684894357) (lf 1144026464598868044) (lf 12684894357) (lf 12684894357)) (node (lf 12685107381) (lf 8043744298613848326220) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 999887087736700942) (lf 827491) (lf 827491)) (node (lf 3195139) (lf 1153043565162250332) (lf 3195139) (lf 3195139))) (node (node (lf 2751782949) (lf 810743596075876398) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 9298240002412830916708) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 990879889287249946) (lf 614443) (lf 614443)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 9371783754641110941742) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 140752723214348) (lf 14698504387) (lf 14698504387)) (node (lf 925805) (lf 828753601639153702) (lf 925805) (lf 925805))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 3691421747) (lf 1035926877187506228) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 846773493613166640) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 1153042461892509732) (lf 679987) (lf 679987))) (node (node (lf 118209782145171) (lf 963870384875814966) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 9372080996614564446262) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 140754334482524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056379) (lf 882809993186279484) (lf 2056379) (lf 2056379))) (node (node (lf 157236471218198) (lf 1080981567373705302) (lf 157236471218198) (lf 157236471218198)) (node (lf 13356277955) (lf 1026938369496236116) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 6493992585651732906004) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277077))) (node (node (node (lf 565253) (lf 3408225) (lf 565253) (lf 565253)) (node (lf 4094042125) (lf 8855401021365870575662) (lf 4094042125) (lf 4094042125)) (node (lf 114912724082829) (lf 124805308399638) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 990893083829436472) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 918829990421299246) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 9371972909123995729972) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 118759604838456) (lf 47834326425623) (lf 47834326425623)) (node (lf 1728691) (lf 7674674293757002055728) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 102263641767994) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 8043744288718243676218) (lf 1531963) (lf 1531963)) (node (lf 139103053766861) (lf 972867688861040652) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513900345000124) (lf 118761216000080) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414891845003001860) (lf 1035953267681312868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 1135039055815114836) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274597) (lf 792721505414152214) (lf 7047274597) (lf 7047274597)) (lf 3309863))) (node (node (node (lf 204817) (lf 3391851) (lf 204817) (lf 204817)) (node (lf 105015240155303) (lf 9372026949020989390894) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027382927) (lf 124807187529788) (lf 14027382927) (lf 14027382927)) (node (lf 13577312605488510992464) (lf 999906880153960516) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027202705) (lf 819754097288069172) (lf 14027202705) (lf 14027202705)) (node (lf 134702859460773) (lf 7896125297933001785398) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 1044959920737026108) (lf 122609976631495) (lf 122609976631495)) (node (lf 138554908639412) (lf 8117459201921619902512) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 120409073868939) (lf 981896877879017548) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227823600260169882) (lf 9298194943326812946490) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967070935) (lf 140751985016844) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099734106302) (lf 140751985492038) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100617059377319) (lf 1135039056419192944) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430036163) (lf 8855464095949909688410) (lf 14430036163) (lf 14430036163)) (node (lf 8855486620552901755048) (lf 1153022669743390742) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408183))) (node (node (node (lf 1646737) (lf 3252619) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 8412553066105004310580) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 1022424878559035428) (lf 7583965261) (lf 7583965261)) (node (lf 141303419117745) (lf 6936768495413189017636) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1220629) (lf 1080962874132037639) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 9298122883533751631926) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311374549144) (lf 140752723689542) (lf 119311374549144) (lf 119311374549144)) (node (lf 16577781943) (lf 1153024871048380472) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832607393) (lf 125353251864660) (lf 14832607393) (lf 14832607393)) (node (lf 138551150198964) (lf 9371909871923351961676) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876195) (lf 855785093800067086) (lf 1876195) (lf 1876195)) (lf 3514795)) (node (node (lf 3288670245) (lf 6863008546213539004462) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 9372026979807314968678) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 6936768489915630878746) (lf 2056429) (lf 2056429)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 352267) (lf 8486421103894734667822) (lf 352267) (lf 352267)) (node (lf 51132458688525) (lf 1022424877082640398) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501005) (lf 828759099197292592) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797105876965343236) (lf 3441023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840787) (lf 8043744285419708792884) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 1022431476434206768) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 855785095410679846) (lf 2007267) (lf 2007267))) (node (node (lf 963870386017198214) (lf 981884783385329718) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825639449) (lf 8412634134196832010298) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956382669815962) (lf 720660612170072076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347548) (lf 972885284268572732) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2885984291) (lf 1144031961552699399) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 1026940568519524436) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 1153018271562596372) (lf 57731273252903) (lf 57731273252903)) (lf 3211543))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 11068532865974057385996) (lf 8486484154289517969454) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 121510062301325) (lf 124809066496022) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194343) (lf 882808891795603516) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473613) (lf 963865986829303854) (lf 3288473613) (lf 3288473613)) (node (lf 64325255864357) (lf 9372026952319524274228) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104419007622332438) (lf 140752723574840) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958565) (lf 1153022671488221232) (lf 958565) (lf 958565))) (node (node (lf 1269787) (lf 1026922978548154426) (lf 1269787) (lf 1269787)) (node (lf 11585104750433446215706) (lf 9298122885732774887482) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 138553297944780) (lf 8560081960708442816524) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093884496544902529118) (lf 17181638846) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 810740302977712260) (lf 1135032459483644004) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1026932878649892996) (lf 8486484176279750525014) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584161893) (lf 882793497961725974) (lf 7584161893) (lf 7584161893)) (lf 3440941))) (node (node (node (lf 79791760605869320014184452) (lf 3375473) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 819754093865517108) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966939847) (lf 124808529707088) (lf 14966939847) (lf 14966939847)) (node (lf 13577312604388730732592) (lf 990906277968969808) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812111379) (lf 918833289090400308) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 8855355989767643299894) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 127558584090728) (lf 122609976533143) (lf 122609976533143)) (node (lf 974935) (lf 999917876343980080) (lf 974935) (lf 974935))) (node (node (lf 12684894363) (lf 1035940073541779532) (lf 12684894363) (lf 12684894363)) (node (lf 8389107771) (lf 9372080998813587701818) (lf 8389107771) (lf 8389107771)) (node (lf 139652943790294) (lf 720660612304289806) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304359002353) (lf 140751985573968) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 127005875298467) (lf 1144046255673950320) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466154191170060422) (lf 9298194960918998990938) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 8117504223624242528278) (lf 909421) (lf 909421)) (lf 3359035))) (node (node (node (lf 7379454317793767374980) (lf 3449251) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 401449) (lf 9371783757939645825076) (lf 401449) (lf 401449)) (node (lf 14027432137) (lf 1044959919126413348) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464107209818288) (lf 8560081973902582349860) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10182981044251920580612) (lf 1144013269854748677) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642841239) (lf 8855419040162426601526) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961290) (lf 140752723771472) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 206716105818216) (lf 140750240546872) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 14832607373) (lf 131950321729620) (lf 14832607373) (lf 14832607373)) (node (lf 140200551833775) (lf 9298140910026889052236) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876069) (lf 140750240202766) (lf 1876069) (lf 1876069)) (lf 3211529)) (node (node (lf 7046832169) (lf 8412535048407959912494) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 138001326563388) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 6936804518712649908250) (lf 1958091) (lf 1958091)) (lf 3293509)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 963865983540953134) (lf 11745452171) (lf 11745452171)) (node (lf 51132458639373) (lf 1022418280415428628) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517101) (lf 118759068270640) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 95666437472263) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 8412697181293080428596) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 846777891659677752) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023651) (lf 8560136018197622521894) (lf 2023651) (lf 2023651))) (node (node (lf 3825410071) (lf 1135007170581987382) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974313) (lf 9371864826031473524794) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369947) (lf 882793497290637324) (lf 8389369947) (lf 8389369947)) (node (lf 114852565098911132447113276) (lf 1153035866433257532) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11476967587) (lf 1035947770123173978) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 1144034160575987796) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288167) (lf 972880883537641492) (lf 135805324288167) (lf 135805324288167)) (lf 3408159))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 11142049619144025096206) (lf 8486529190285791756334) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 8707800064226900869260) (lf 846761398985261082) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 999902482107449404) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715087) (lf 1035923580867362862) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025196665124454420) (lf 7896044233139708969014) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 1022424880169648188) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566549) (lf 972880885416689712) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738707979) (lf 1135009369605242938) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559963) (lf 8855419042361449857082) (lf 105016045559963) (lf 105016045559963)) (node (lf 778331) (lf 972880883000770572) (lf 778331) (lf 778331)) (node (lf 14093884496544902529118) (lf 972891881875308612) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1026919682362613892) (lf 1080990363332509798) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12027664485213765386246) (lf 9298185951520720978006) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608659657) (lf 140748227002390) (lf 128108608659657) (lf 128108608659657)) (lf 3408175))) (node (node (node (lf 1384583) (lf 3482023) (lf 1384583) (lf 1384583)) (node (lf 105015105872015) (lf 8486322028001467220020) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978771065159878) (lf 127558583844968) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 141303419347177) (lf 122060287508574) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 981883683739484212) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1026920777310175286) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 124809066872900) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 1153042462697816112) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684845197) (lf 1135019265344110668) (lf 12684845197) (lf 12684845197)) (node (lf 499765) (lf 1035940071327039564) (lf 499765) (lf 499765)) (node (lf 193520355475536) (lf 104464343220238) (lf 193520355475536) (lf 193520355475536)) (node (lf 141304291885296) (lf 1044956074325377116) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 8486322021408760414342) (lf 1144052852877934716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028807) (lf 9372081016405773746266) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 828750302701617178) (lf 909387) (lf 909387)) (lf 3506491))) (node (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 132503030849681) (lf 8412634130898297126964) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948497) (lf 828753599156125734) (lf 16174948497) (lf 16174948497)) (node (lf 958563) (lf 8117396144929766834212) (lf 958563) (lf 958563))) (node (node (lf 12147957909) (lf 837769595174993974) (lf 12147957909) (lf 12147957909)) (node (lf 135802505322647) (lf 8855464076158700388406) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825607806998102042) (lf 127558584303720) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 206715971502136) (lf 1153035866164822072) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 990895282853200012) (lf 139646433132549) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 139650796044462) (lf 9298185946023162839116) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076771388835266596) (lf 1153042460416114702) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178765)) (node (node (lf 12416524455) (lf 7527109347266800336942) (lf 12416524455) (lf 12416524455)) (node (lf 6107521035) (lf 1022418279878557708) (lf 6107521035) (lf 6107521035)) (node (lf 2056395) (lf 999917874867585050) (lf 2056395) (lf 2056395)) (lf 3293511))))) (node (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 8486340039101441851438) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 124809066414092) (lf 1663171) (lf 1663171)) (node (lf 7584194661) (lf 846766900637040676) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 1080961229026295952) (lf 963869282075836468) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5839167571) (lf 124809066627110) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 140750240383012) (lf 974899) (lf 974899))) (node (node (lf 5838921751) (lf 100064618512438) (lf 5838921751) (lf 5838921751)) (node (lf 9076626847213796245654) (lf 9371981917422762115126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 1044959922884509788) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072827) (lf 8560280143281303289912) (lf 2072827) (lf 2072827))) (node (node (lf 6375563279) (lf 1026938371845161046) (lf 6375563279) (lf 6375563279)) (node (lf 21475328048) (lf 9372026965513663807564) (lf 21475328048) (lf 21475328048)) (node (lf 9003074085041039229124) (lf 846764700808478740) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178773))) (node (node (node (lf 106501) (lf 3539291) (lf 106501) (lf 106501)) (node (lf 4094042155) (lf 1144009971320127534) (lf 4094042155) (lf 4094042155)) (node (lf 100344827939109294114897932) (lf 1022438071625023508) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 104465953980472) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 819750798753185838) (lf 11745239183) (lf 11745239183)) (node (lf 12550824083) (lf 8486529193584326639668) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726246480931749908) (lf 1022431476971077688) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056371) (lf 6936804530807277813808) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 918836587491065914) (lf 14563877015) (lf 14563877015)) (node (lf 833265998702641304) (lf 1080966172667183162) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369941) (lf 140748226920460) (lf 8389369941) (lf 8389369941)) (node (lf 141304224522429) (lf 1153042463503122492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8338730055520019054755) (lf 1144034161046044762) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 1080990361923141716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 140751985082388) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309861))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 97318524510375) (lf 9298194936729743179822) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966989003) (lf 124806382223408) (lf 14966989003) (lf 14966989003)) (node (lf 1958063) (lf 936856485370658884) (lf 1958063) (lf 1958063))) (node (node (lf 14026940557) (lf 1144009971790233646) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 9297996782744185028662) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 124809066807356) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 118760007925808) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 112159246417996) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 9298185936127558189114) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087639) (lf 1153035863212032012) (lf 6376087639) (lf 6376087639)) (node (lf 141304358756543) (lf 140751985475652) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88859811084653856798556166) (lf 1144040757645852679) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512067) (lf 9372026971011221946454) (lf 13490512067) (lf 13490512067)) (node (lf 132506789388457) (lf 8117360108436166410262) (lf 132506789388457) (lf 132506789388457)) (lf 3424565))) (node (node (node (lf 1646725) (lf 3424627) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715651726) (lf 837768492375031860) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978770662473870) (lf 1022418281489170468) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419314385) (lf 140752387833950) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013756563) (lf 1035926879402246196) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 8412679167994082541622) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311374549144) (lf 124809066889286) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783959) (lf 972880885953560632) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832378005) (lf 117656670355540) (lf 14832378005) (lf 14832378005)) (node (lf 139100906021045) (lf 8486466156383682871372) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 140748226936846) (lf 843875) (lf 843875)) (node (lf 3227907) (lf 1153049062720471132) (lf 3227907) (lf 3227907))) (node (node (lf 3288670247) (lf 8043591159733843034158) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 9372026978707803340900) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 999887088542007322) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1138823) (lf 1138823)) (node (lf 385067) (lf 918829987132964910) (lf 385067) (lf 385067)) (node (lf 14698504331) (lf 124805308334094) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 104464746020902) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 1080962874132299828) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 1022420481317765168) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 6789194543922755797030) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 819738705199775878) (lf 981884780365135877) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825655861) (lf 918836584202731578) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029675162) (lf 140753059471464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 118760008024124) (lf 2072701) (lf 2072701))) (node (node (lf 157236471218190) (lf 1135024762768031830) (lf 157236471218190) (lf 157236471218190)) (node (lf 13624713411) (lf 1080981565829988436) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 6789140490831622602772) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293461))) (node (node (node (lf 1155205) (lf 3440993) (lf 1155205) (lf 1155205)) (node (lf 4093943821) (lf 9298122879135705120814) (lf 4093943821) (lf 4093943821)) (node (lf 121510062301381) (lf 846759199962005526) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 999900283084193848) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 95666437783598) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286629) (lf 8855473082258443518004) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232641372183) (lf 990893079735795768) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 972878686393401392) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458905) (lf 963872583764852794) (lf 12416458905) (lf 12416458905)) (node (lf 33539064487963) (lf 8412679170193105797178) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832853197) (lf 8191093036038052151308) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 120960776126556) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517145063587) (lf 1080989263820882020) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412634141899923931268) (lf 1144046255204073556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161895) (lf 828750302433181718) (lf 7584161895) (lf 7584161895)) (lf 3326247))) (node (node (node (lf 335889) (lf 3457387) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 9372080992216517935150) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845521) (lf 15235268768) (lf 16040845521) (lf 16040845521)) (node (lf 13577312605488510992432) (lf 140750643003460) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7674638256168252850316) (lf 837768495663366196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702859460757) (lf 8043699250522946633782) (lf 134702859460757) (lf 134702859460757)) (node (lf 122609976631447) (lf 140752723607612) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 8117504237917893689392) (lf 2023543) (lf 2023543))) (node (node (lf 981886983751221386) (lf 981896878013235276) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1548349) (lf 9371981919621785370682) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 1153042460281896972) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099733975230) (lf 990910679236706384) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127005875314855) (lf 1135039055815114759) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503777987) (lf 9298185953719744233562) (lf 15503777987) (lf 15503777987)) (node (lf 1049465172316979368) (lf 1153024868766679062) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424567))) (node (node (node (lf 1384601) (lf 3375481) (lf 1384601) (lf 1384601)) (node (lf 401455) (lf 8486340042399976734772) (lf 401455) (lf 401455)) (node (lf 5436448785) (lf 1022431475628900388) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464107210014928) (lf 972874287541518372) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 46732801122323) (lf 1080962875676033076) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505339063) (lf 9371909859828724056118) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564262040) (lf 124809066971216) (lf 14564262040) (lf 14564262040)) (node (lf 16577650871) (lf 118760007991352) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684796045) (lf 125353386082388) (lf 12684796045) (lf 12684796045)) (node (lf 105015911309487) (lf 8412697194487219961932) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892579) (lf 1153022669206519822) (lf 1892579) (lf 1892579)) (lf 3547567)) (node (node (lf 3825541157) (lf 819750795330633774) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 9372081023002843512934) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 855780696558796826) (lf 1941707) (lf 1941707)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 8855355985369596788782) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 124809066430478) (lf 51132727140421) (lf 51132727140421)) (node (lf 1024109) (lf 846773497706807344) (lf 1024109) (lf 1024109))) (node (node (lf 13758472331) (lf 3473791) (lf 13758472331) (lf 13758472331)) (node (lf 12282405043) (lf 8855401024664405458996) (lf 12282405043) (lf 12282405043)) (node (lf 981902380672499858) (lf 1022438073504071728) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007251) (lf 7305739406784581795878) (lf 2007251) (lf 2007251))) (node (node (lf 963870385950048390) (lf 1026920779524898870) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 466997) (lf 8486421110491804434490) (lf 466997) (lf 466997)) (node (lf 1810525) (lf 792721504743063564) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 8117450201319434911804) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3422855203) (lf 1144031962157006934) (lf 3422855203) (lf 3422855203)) (node (lf 8338874188302428700867) (lf 1035947767908483156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 6936804515414115024916) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277079))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 11068532865973654683660) (lf 8855419035764380090414) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 130306155323533) (lf 140752723296278) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114734831) (lf 936852087324147772) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957261) (lf 981880385338818606) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 9372080995515052818484) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248573974) (lf 104466221916220) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 958549) (lf 855787295105056816) (lf 958549) (lf 958549))) (node (node (lf 6107127827) (lf 1035930177937129530) (lf 6107127827) (lf 6107127827)) (node (lf 94905178115550791936065562) (lf 9371909862027747311674) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 1153018271025725452) (lf 1826911) (lf 1826911)) (node (lf 1720444884832141422) (lf 140752253861980) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1026913085091496068) (lf 1144039658604183652) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630279) (lf 8855419057754612645974) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 118757994446870) (lf 7047258185) (lf 7047258185)) (lf 3457325))) (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 105015105904807) (lf 7896026217641687826484) (lf 105015105904807) (lf 105015105904807)) (node (lf 14966939791) (lf 15235481760) (lf 14966939791) (lf 14966939791)) (node (lf 132507192074449) (lf 999913477223727184) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1812127763) (lf 98964972666932) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 9298077847537477845046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 17181728958) (lf 135804116066455) (lf 135804116066455)) (node (lf 974903) (lf 140751985311792) (lf 974903) (lf 974903))) (node (node (lf 14832378011) (lf 1080976069681348684) (lf 14832378011) (lf 14832378011)) (node (lf 4094124085) (lf 963882476215369804) (lf 4094124085) (lf 4094124085)) (node (lf 6376104017) (lf 792721504877281294) (lf 6376104017) (lf 6376104017)) (node (lf 141304291885296) (lf 8560280156475442823248) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 127005875364007) (lf 1144046255204073479) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 9371981937213971415130) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 999917874599149590) (lf 893003) (lf 893003)) (lf 3391803))) (node (node (node (lf 1006739467) (lf 3473785) (lf 1006739467) (lf 1006739467)) (node (lf 401425) (lf 918833285667848244) (lf 401425) (lf 401425)) (node (lf 16174948557) (lf 140752723410980) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464106941382832) (lf 1153018272636338212) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10182981059645083369476) (lf 1144013270325116980) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 9298140897932261146678) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 124809335472220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693418338862825528) (lf 972885284000137272) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 846764701211852940) (lf 131950455947348) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015844192430) (lf 9371927886321861476428) (lf 105015844192430) (lf 105015844192430)) (node (lf 57731139018789) (lf 8117504219226196017166) (lf 57731139018789) (lf 57731139018789)) (lf 3227913)) (node (node (lf 7046897705) (lf 8486322024702932336686) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 124805308317708) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 1153024869035114522) (lf 1958059) (lf 1958059)) (lf 3342661)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 981880382318870574) (lf 12550758563) (lf 12550758563)) (node (lf 59929625468941) (lf 846758100450377748) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175177933) (lf 990888685782925360) (lf 16175177933) (lf 16175177933))) (node (node (lf 3154255887) (lf 138547525812229) (lf 3154255887) (lf 3154255887)) (node (lf 12550856883) (lf 8486484157588052852788) (lf 12550856883) (lf 12550856883)) (node (lf 51132995510293) (lf 1022420481854636088) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023635) (lf 1153024869840420902) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 1135007170716205110) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974297) (lf 963872580610719802) (lf 101717107974297) (lf 101717107974297)) (node (lf 51133398294605) (lf 936836692819181580) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224719069) (lf 990910677894529084) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013838499) (lf 1080983766262743130) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 1035953265466703956) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 1153024868632461332) (lf 128108608413863) (lf 128108608413863)) (lf 3490079))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 11142328842871013457958) (lf 8855464071760653877294) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8707854109071898132620) (lf 1022424877887946778) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958119) (lf 140750106132540) (lf 1958119) (lf 1958119))) (node (node (lf 11879456911) (lf 1080959577006932014) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593222676) (lf 8043618185729653817398) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 891816086956720188) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 8117414165925346115632) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404369013426299748362) (lf 1135009369739460666) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105015911276715) (lf 9298140900131284402234) (lf 105015911276715) (lf 105015911276715)) (node (lf 8523604055) (lf 8191201122429109239820) (lf 8523604055) (lf 8523604055)) (node (lf 141304358953183) (lf 1153035866970128452) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1368103) (lf 1080990363466727526) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 9371972927815693402198) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608659625) (lf 6789149499130388987926) (lf 128108608659625) (lf 128108608659625)) (lf 3440943))) (node (node (node (lf 1646727) (lf 3506545) (lf 1646727) (lf 1646727)) (node (lf 131403384938639) (lf 8855256909476329340980) (lf 131403384938639) (lf 131403384938639)) (node (lf 999913480043151502) (lf 17181728928) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507057856721) (lf 127557845647464) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161191059) (lf 981883680853491719) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 1080963973643927606) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1022438074846249028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 1153043562209460272) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832328845) (lf 1144026463994478597) (lf 14832328845) (lf 14832328845)) (node (lf 8389107765) (lf 1080976068271833164) (lf 8389107765) (lf 8389107765)) (node (lf 23623090256) (lf 882793497424855054) (lf 23623090256) (lf 23623090256)) (node (lf 17249059056) (lf 140752254074972) (lf 17249059056) (lf 17249059056))) (node (node (lf 8486322024707362447494) (lf 6715425586424339398702) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5436416069) (lf 8855473108646722584676) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 104464343318554) (lf 909355) (lf 909355)) (lf 3522875))) (node (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 97318457376912) (lf 8486421107193269551156) (lf 97318457376912) (lf 97318457376912)) (node (lf 132505178579145) (lf 846767996055027750) (lf 132505178579145) (lf 132505178579145)) (node (lf 958547) (lf 1153022670682914852) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 837769595309211702) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968320663) (lf 9298185933928534933558) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350227) (lf 17181638755) (lf 122610379350227) (lf 122610379350227)) (node (lf 1024123) (lf 990910677626093624) (lf 1024123) (lf 1024123))) (node (node (lf 990895282450497676) (lf 139646903238740) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 139650796011694) (lf 9371972922318135263308) (lf 139650796011694) (lf 139650796011694)) (node (lf 134705812644037) (lf 720658413683654676) (lf 134705812644037) (lf 134705812644037)) (lf 3195149)) (node (node (lf 15637749927) (lf 837765193840148526) (lf 15637749927) (lf 15637749927)) (node (lf 1679563) (lf 846753702403866636) (lf 1679563) (lf 1679563)) (node (lf 2056363) (lf 140751985131546) (lf 2056363) (lf 2056363)) (lf 3342663))))) (node (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 8855274920576303972398) (lf 15637815465) (lf 15637815465)) (node (lf 1794251) (lf 1022438071088152588) (lf 1794251) (lf 1794251)) (node (lf 8389533805) (lf 118758262964260) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 131953274978448) (lf 981883680853753908) (lf 131953274978448) (lf 131953274978448)) (node (lf 6107603027) (lf 1044959919260631078) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 1044953871812460580) (lf 811091) (lf 811091))) (node (node (lf 84023517546404981246148614) (lf 963870384741597238) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 9298239977124063477814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 140752253116508) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089211) (lf 1153042463234687032) (lf 2089211) (lf 2089211))) (node (node (lf 6375530511) (lf 1035945570965700694) (lf 6375530511) (lf 6375530511)) (node (lf 21475295280) (lf 9372081008709192351820) (lf 21475295280) (lf 21475295280)) (node (lf 9003074085041039229092) (lf 118757994430484) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195157))) (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (node (lf 4094042149) (lf 8043744282121173909550) (lf 4094042149) (lf 4094042149)) (node (lf 114912724082885) (lf 1044959918052671508) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 936849888300892216) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 837765197128482862) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 8855464075059188760628) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509764628) (lf 118759604641848) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1859795) (lf 855785096081768496) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 918836587625283642) (lf 10805780629) (lf 10805780629)) (node (lf 101717040758936) (lf 1135009369000935482) (lf 101717040758936) (lf 101717040758936)) (node (lf 8389369933) (lf 6493992581253686394892) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 1153043563014766652) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 1144034161180262490) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 1135033558256894036) (lf 125907571876035) (lf 125907571876035)) (node (lf 1908841) (lf 720660612841160726) (lf 1908841) (lf 1908841)) (lf 3211559))) (node (node (node (lf 204807) (lf 3457383) (lf 204807) (lf 204807)) (node (lf 105015240155307) (lf 9371981913024715604014) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027415695) (lf 124806919094328) (lf 14027415695) (lf 14027415695)) (node (lf 1974385) (lf 118760410447940) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 1144009971924451374) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025317) (lf 9371783759039157452854) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 990895278759051324) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 990896383438061616) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698373275) (lf 963882479369502796) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 9371972912422530613306) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523604059) (lf 990910674673303564) (lf 8523604059) (lf 8523604059)) (node (lf 140204310257855) (lf 1153042464039993412) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88859811120682653817520134) (lf 1144040758250029158) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430052551) (lf 9372081014206750490710) (lf 14430052551) (lf 14430052551)) (node (lf 1080992019110461640) (lf 6936804516513626652694) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473717))) (node (node (node (lf 1253521) (lf 3506547) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715618958) (lf 7896044232040197341236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 846766896543399972) (lf 1712209) (lf 1712209)) (node (lf 141303419314353) (lf 140753058922600) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14161240211) (lf 1080962874132037637) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 8486466144289054965814) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564376728) (lf 1022438074980466758) (lf 14564376728) (lf 14564376728)) (node (lf 17114783927) (lf 8117414170323392626744) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684894349) (lf 117656804573268) (lf 12684894349) (lf 12684894349)) (node (lf 16980091067) (lf 8855401037858544992332) (lf 16980091067) (lf 16980091067)) (node (lf 811075) (lf 6936768483318561112078) (lf 811075) (lf 811075)) (lf 3416479)) (node (node (lf 3825541159) (lf 8855247898978539700270) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 9372081021903331885156) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 140748227035162) (lf 1958125) (lf 1958125)) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 7896125293534955274286) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 846754801915494414) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 118758397181990) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 1135006070466052148) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 124807321878576) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 8560081975002093977638) (lf 2023669) (lf 2023669))) (node (node (lf 963853893275631750) (lf 981884783251111990) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655861) (lf 7896125300132025040954) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029609626) (lf 720657313635139596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 999903583498125372) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805772432) (lf 1135024762902249558) (lf 10805772432) (lf 10805772432)) (node (lf 14161584323) (lf 1135024762163740756) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 6789194534027151147028) (lf 1892455) (lf 1892455)) (lf 3326229))) (node (node (node (lf 1220741) (lf 3473761) (lf 1220741) (lf 1220741)) (node (lf 11068532865974057386020) (lf 9371909855430677545006) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 130306155323589) (lf 1022420479572934678) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 140749837697080) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 95666572001326) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286613) (lf 9371981916323250487348) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248672326) (lf 1044959920468590648) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007157) (lf 8117396151526836600880) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 981886982274367546) (lf 14563942553) (lf 14563942553)) (node (lf 11585104750433446281258) (lf 8486466146488078221370) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 16980353243) (lf 972874285930905612) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 122060287754334) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229436579) (lf 1080989263955099748) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 1144052852273938516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274569) (lf 846764700942696470) (lf 7047274569) (lf 7047274569)) (lf 3375405))) (node (node (node (lf 335897) (lf 3506539) (lf 335897) (lf 335897)) (node (lf 105015240155279) (lf 6863008549512073887796) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966988943) (lf 124807724400708) (lf 14966988943) (lf 14966988943)) (node (lf 13577312605488510795824) (lf 118760544665670) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 837768495797583924) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 8412634131997808754742) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 140754334220348) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040503) (lf 1153035865627951152) (lf 1040503) (lf 1040503))) (node (node (lf 10805797013) (lf 1026932874152804428) (lf 10805797013) (lf 10805797013)) (node (lf 4094124085) (lf 9298239979323086733370) (lf 4094124085) (lf 4094124085)) (node (lf 17114587355) (lf 720657313769357326) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099197104318) (lf 999917878491463760) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 100617059360931) (lf 1135039056553410672) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023044291) (lf 9371972930014716657754) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080992019110232232) (lf 118760007712790) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3473719))) (node (node (node (lf 1646745) (lf 3408249) (lf 1646745) (lf 1646745)) (node (lf 7583703087) (lf 8855274923874838855732) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 124809066610724) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107210014896) (lf 8117360116132747804708) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 46732801155093) (lf 1135006071070359604) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 8412697182392592056374) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1022438075651555408) (lf 1794139) (lf 1794139)) (node (lf 1144050110474928310) (lf 990896383974932536) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14832279693) (lf 126452763508820) (lf 14832279693) (lf 14832279693)) (node (lf 140200551866551) (lf 8486484170782192386124) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859779) (lf 1153024868229808142) (lf 1859779) (lf 1859779)) (lf 3383707)) (node (node (lf 7046766629) (lf 7896026214343152943150) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 9372081028500401651824) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 8191147086930162090010) (lf 1941675) (lf 1941675)) (lf 3178821)))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 9298077843139431333934) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 124805308383252) (lf 44535388872717) (lf 44535388872717)) (node (lf 893005) (lf 104465417109552) (lf 893005) (lf 893005))) (node (node (lf 13758505101) (lf 3506559) (lf 13758505101) (lf 13758505101)) (node (lf 12550840499) (lf 9298122882434240004148) (lf 12550840499) (lf 12550840499)) (node (lf 51132995625029) (lf 1044959919931719728) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007219) (lf 972878685722312742) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 1035927978779656246) (lf 1253401) (lf 1253401)) (node (lf 466985) (lf 8855355991966666555450) (lf 466985) (lf 466985)) (node (lf 6241869909) (lf 846764700271607820) (lf 6241869909) (lf 6241869909)) (node (lf 14020088513050675216444) (lf 1153029269363392572) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 87650737709102135901454371) (lf 1026940570734198874) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1613893) (lf 1080983764853276756) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 972878684514353172) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162395))) (node (node (node (lf 122887) (lf 3375461) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 9298140893534214635566) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 124805308432410) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974511) (lf 118759873577020) (lf 1974511) (lf 1974511))) (node (node (lf 5436219409) (lf 1026916381478387758) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337380) (lf 7527109351664846848054) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038389123694614) (lf 124807321976892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958517) (lf 7231970450385677025328) (lf 958517) (lf 958517))) (node (node (lf 6107389979) (lf 1080966174076698682) (lf 6107389979) (lf 6107389979)) (node (lf 11585104749883086422042) (lf 8412697184591615311930) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6376087639) (lf 7231952416195958210572) (lf 6376087639) (lf 6376087639)) (node (lf 1720444884832141406) (lf 140752388079710) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 8412526037914533249156) (lf 1144039658134208519) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 9298140915524447191126) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258153) (lf 990879889018814486) (lf 7047258153) (lf 7047258153)) (lf 3522861))) (node (node (node (lf 1187975) (lf 3441009) (lf 1187975) (lf 1187975)) (node (lf 96218744414351) (lf 8043600170231632674868) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966907023) (lf 124809335013468) (lf 14966907023) (lf 14966907023)) (node (lf 141303419363537) (lf 140751448309840) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10134659219) (lf 98965106884660) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 9371864823832450269238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 1022425980218163268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 8191345257408394657840) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094669) (lf 1080976069815566412) (lf 10403094669) (lf 10403094669)) (node (lf 68723570860085) (lf 981896874993287244) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520355475536) (lf 828750301896310798) (lf 193520355475536) (lf 193520355475536)) (node (lf 141304291885296) (lf 1153042464845299792) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 6715398561535624495238) (lf 1144046255808168048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 9298239996915272777818) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 140751985098774) (lf 892971) (lf 892971)) (lf 3440955))) (node (node (node (lf 1812045835) (lf 3506553) (lf 1812045835) (lf 1812045835)) (node (lf 925745) (lf 7896125296833490157620) (lf 925745) (lf 925745)) (node (lf 14027432081) (lf 1022413883576811558) (lf 14027432081) (lf 14027432081)) (node (lf 9445818463007429755056) (lf 6936804524210208047140) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10182981059645284720644) (lf 1144013269854748679) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015642742935) (lf 9371927874227233570870) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357895706) (lf 124809469689950) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 206716105818168) (lf 1153029269094957112) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 990879889287708812) (lf 138547391594580) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1144019321196298414) (lf 8486529206778466173004) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 107598678076773038304280644) (lf 999917874062278670) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260681)) (node (node (lf 11342766245) (lf 8855256906177794457646) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1022407284762116108) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 118760007745562) (lf 1859787) (lf 1859787)) (lf 3162439)))) (node (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 1026916379263664174) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 1022420479438716948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 999895885037682736) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154239499) (lf 810743599364210734) (lf 3154239499) (lf 3154239499)) (node (lf 12282388643) (lf 8855419039062914973748) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262509879364) (lf 846777893270290488) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023603) (lf 1153029267886997542) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 1144014369836744758) (lf 10268893333) (lf 10268893333)) (node (lf 833265998702641304) (lf 981886979388637242) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 68725718605909) (lf 118757994364940) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719037) (lf 999917877149286460) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11476983971) (lf 1080983766396960858) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 1080989262411497556) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 140750240251924) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522847))) (node (node (node (lf 1171591) (lf 3506533) (lf 1171591) (lf 1171591)) (node (lf 11142328842871013457934) (lf 9298185929530488422446) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8707854107422429315212) (lf 1044959918455324698) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 14497071264) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940559) (lf 1080959577141149742) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 8412553067204515938358) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 936852083230507068) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564565) (lf 8191201142220318539824) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627475) (lf 1144016568860000314) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 9371927876426256826426) (lf 105015911276699) (lf 105015911276699)) (node (lf 778327) (lf 8560136003903971360780) (lf 778327) (lf 778327)) (node (lf 141304358953151) (lf 990910678431400004) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 56628003282983) (lf 1135033558861054054) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 9298194958719975735382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 1153012774138593302) (lf 132506789404873) (lf 132506789404873)) (lf 3457327))) (node (node (node (lf 1187973) (lf 3539313) (lf 1187973) (lf 1187973)) (node (lf 7010555477762724118670) (lf 9297978767246163886132) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074081079438) (lf 17181925536) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 141303419347153) (lf 17181638816) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403111059) (lf 981883683873701940) (lf 10403111059) (lf 10403111059)) (node (lf 11437512781245968695334) (lf 1135007169977679926) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9076798002144061472918) (lf 1022439174357893188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 1153049059767681072) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832607387) (lf 1144026464464650316) (lf 14832607387) (lf 14832607387)) (node (lf 1024061) (lf 1135019264605585484) (lf 1024061) (lf 1024061)) (node (lf 23623073872) (lf 118757994381326) (lf 23623073872) (lf 23623073872)) (node (lf 17249042672) (lf 140752388292702) (lf 17249042672) (lf 17249042672))) (node (node (lf 8486322024707295297670) (lf 6862999539014284247086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 9298194966416557129828) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 882793498230161434) (lf 811083) (lf 811083)) (lf 3350935))) (node (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 131953275027624) (lf 8855355988668131672116) (lf 131953275027624) (lf 131953275027624)) (node (lf 132505178579089) (lf 1022420480646676518) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 972880884611383332) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 918834388467810358) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9371972910223507357750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350171) (lf 17181728984) (lf 122610379350171) (lf 122610379350171)) (node (lf 1040507) (lf 999917876880851000) (lf 1040507) (lf 1040507))) (node (node (lf 990895282853150860) (lf 139646433132551) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4094107697) (lf 8855473095452583051340) (lf 4094107697) (lf 4094107697)) (node (lf 134705812644005) (lf 720660612706942996) (lf 134705812644005) (lf 134705812644005)) (lf 3244301)) (node (node (lf 11879653541) (lf 7896044228741662457902) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 1022420478901846028) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 1153042461221421082) (lf 1663147) (lf 1663147)) (lf 3457357))))) (node (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 9297996778346138517550) (lf 15637881001) (lf 15637881001)) (node (lf 1663115) (lf 1044959917515800588) (lf 1663115) (lf 1663115)) (node (lf 7584194637) (lf 140748495519780) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 3506557) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1026919677798547508) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 140752723427366) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 140751985213476) (lf 811059) (lf 811059))) (node (node (lf 118209782161559) (lf 963870381587218439) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 9372026953419035902006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 140752723869788) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056411) (lf 1153049060304551992) (lf 2056411) (lf 2056411))) (node (node (lf 157231907782670) (lf 1035945571099918422) (lf 157231907782670) (lf 157231907782670)) (node (lf 4765294659) (lf 981902372551442516) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 140748226986004) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227925))) (node (node (node (lf 303109) (lf 3375457) (lf 303109) (lf 303109)) (node (lf 3288637453) (lf 8412679163596036030510) (lf 3288637453) (lf 3288637453)) (node (lf 121510062301387) (lf 140752723279892) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523751535) (lf 118759605141560) (lf 8523751535) (lf 8523751535))) (node (node (lf 783705509597364358) (lf 837765197262700590) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638579221) (lf 9298185932829023305780) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 124809066774584) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 7231952435987167510576) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 102263507550266) (lf 12416393365) (lf 12416393365)) (node (lf 101716906541208) (lf 1144016568389894202) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725718556749) (lf 6789140486433576091660) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445872513900345131196) (lf 1153049060572987452) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6778429477) (lf 1035953267547095140) (lf 6778429477) (lf 6778429477)) (node (lf 125907840311491) (lf 1144040757645852756) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 747685509140365334) (lf 62129454243941) (lf 62129454243941)) (lf 3227943))) (node (node (node (lf 204805) (lf 3359083) (lf 204805) (lf 204805)) (node (lf 97318524510351) (lf 9298239972726016966702) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966988999) (lf 103364831240252) (lf 14966988999) (lf 14966988999)) (node (lf 62129454063665) (lf 990899680899203140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027071633) (lf 819754097153851444) (lf 14027071633) (lf 14027071633)) (node (lf 103915996881045) (lf 918834385179476022) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 1044938474623098940) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 1044939578966605872) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073868947) (lf 963882479503720524) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 8855473085556978401338) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604055) (lf 1044953870201847820) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106334) (lf 8117504250012521594950) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88859811120685952419553286) (lf 1135039055815114757) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503794375) (lf 8486529214475047567450) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110461608) (lf 855785094336938006) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522869))) (node (node (node (lf 1384593) (lf 3539315) (lf 1384593) (lf 1384593)) (node (lf 8781505959233624260750) (lf 8043618184630142189620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448841) (lf 1022420480512458788) (lf 5436448841) (lf 5436448841)) (node (lf 132506789224625) (lf 6789194542823244169252) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7748434236364146507923) (lf 1080962875541815348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 8855401025763917086774) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311374549144) (lf 1044959921408114758) (lf 119311374549144) (lf 119311374549144)) (node (lf 16577781975) (lf 8191201146618365050936) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832377997) (lf 119855827861588) (lf 14832377997) (lf 14832377997)) (node (lf 16980091061) (lf 9298122895628379537484) (lf 16980091061) (lf 16980091061)) (node (lf 811043) (lf 855780695753490446) (lf 811043) (lf 811043)) (lf 3482023)) (node (node (lf 7046766631) (lf 9371756733043346669614) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 9298240003512342544486) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 6789194537325686030362) (lf 1941731) (lf 1941731)) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 483371) (lf 8043699246124900122670) (lf 483371) (lf 483371)) (node (lf 44535388921869) (lf 124807321600014) (lf 44535388921869) (lf 44535388921869)) (node (lf 893029) (lf 140748629737510) (lf 893029) (lf 893029))) (node (node (lf 5167489035) (lf 3408255) (lf 5167489035) (lf 5167489035)) (node (lf 3959840803) (lf 1144013269855010868) (lf 3959840803) (lf 3959840803)) (node (lf 14698569923) (lf 1022424879364341808) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 1153018272770555942) (lf 2056437) (lf 2056437))) (node (node (lf 7896026202252887867526) (lf 981884780365135879) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 466999) (lf 8043699252721969889338) (lf 466999) (lf 466999)) (node (lf 9224362949183415074970) (lf 720658413146783756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 68727329235005) (lf 140750240579644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2617548835) (lf 1144031962022789206) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1144031961552699476) (lf 14161600707) (lf 14161600707)) (node (lf 65427989127207) (lf 6936768486617095995412) (lf 65427989127207) (lf 65427989127207)) (lf 3162391))) (node (node (node (lf 1351813) (lf 3490145) (lf 1351813) (lf 1351813)) (node (lf 11068532859376584917004) (lf 8412697177994545545262) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 114912724033677) (lf 1022424877619511318) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 104466222415932) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 963865986695086126) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 9298239976024551850036) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672278) (lf 140749837197368) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1024117) (lf 8191183127821809025072) (lf 1024117) (lf 1024117))) (node (node (lf 14564139161) (lf 981886982408585274) (lf 14564139161) (lf 14564139161)) (node (lf 11585104750433446281242) (lf 8855401027962940342330) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16980353229) (lf 8191147079233580695564) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 127557845893224) (lf 2089087) (lf 2089087))) (node (node (lf 125906229469349) (lf 1135032459349426276) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878448541828) (lf 8412697199984778100822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274537) (lf 104464343285782) (lf 7047274537) (lf 7047274537)) (lf 3391789))) (node (node (node (lf 598041) (lf 3285391) (lf 598041) (lf 598041)) (node (lf 131404458762415) (lf 7527091336166825705524) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730767) (lf 124807858618438) (lf 16040730767) (lf 16040730767)) (node (lf 13577312605488242360368) (lf 118761215754320) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1543675923) (lf 918833288956182580) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 8486421108292781178934) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 124807724646468) (lf 135804653068487) (lf 135804653068487)) (node (lf 974951) (lf 990910677089222704) (lf 974951) (lf 974951))) (node (node (lf 10805797005) (lf 1035940073407561804) (lf 10805797005) (lf 10805797005)) (node (lf 499771) (lf 9372026955618059157562) (lf 499771) (lf 499771)) (node (lf 17114587351) (lf 720658413281001486) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 1044953874765250640) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127005338427555) (lf 1144046255204073477) (lf 127005338427555) (lf 127005338427555)) (node (lf 15503909063) (lf 8855473103149164445786) (lf 15503909063) (lf 15503909063)) (node (lf 1080992018976014504) (lf 140750240268310) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3522871))) (node (node (node (lf 1646761) (lf 3424633) (lf 1646761) (lf 1646761)) (node (lf 7583703087) (lf 9297996781644673400884) (lf 7583703087) (lf 7583703087)) (node (lf 12396716465226405969936) (lf 1022438072698765348) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8892402629997261095088) (lf 8191147092427720228900) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10182836929063844724740) (lf 1135006071204577332) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669463) (lf 8486484158687564480566) (lf 135802102669463) (lf 135802102669463)) (node (lf 52233044189211) (lf 1044959922079203408) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986815033) (lf 1044939579503476792) (lf 7986815033) (lf 7986815033))) (node (node (lf 14832607381) (lf 126452897726548) (lf 14832607381) (lf 14832607381)) (node (lf 140200551866543) (lf 8855419052257054507084) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 118760007647246) (lf 1859747) (lf 1859747)) (lf 3178761)) (node (node (lf 3825606697) (lf 8043600166933097791534) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 15235022971) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 1153018271965249562) (lf 1958115) (lf 1958115)) (lf 3195205)))) (node (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 9371864819434403758126) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140365) (lf 1022407285298987028) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177957) (lf 936845490254381104) (lf 16175177957) (lf 16175177957))) (node (node (lf 918813498284261508) (lf 3539327) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170915) (lf 9371909858729212428340) (lf 12148170915) (lf 12148170915)) (node (lf 51132995624981) (lf 140752723509296) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056439) (lf 1153022670817132582) (lf 2056439) (lf 2056439))) (node (node (lf 1677910037) (lf 1080963975053443126) (lf 1677910037) (lf 1677910037)) (node (lf 466969) (lf 9298077849736501100602) (lf 466969) (lf 466969)) (node (lf 6241869901) (lf 104464343203852) (lf 6241869901) (lf 6241869901)) (node (lf 14020088513050138345532) (lf 1153030368875036732) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11208532131) (lf 1026940570868416602) (lf 11208532131) (lf 11208532131)) (node (lf 55530505150531) (lf 1135026961187029076) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805324288199) (lf 1153022669609173012) (lf 135805324288199) (lf 135805324288199)) (lf 3359007))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 26941189316623) (lf 9371927869829187059758) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 1022407285701640218) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194287) (lf 990895282852692028) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956877) (lf 1035923580733145134) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 837769591886659638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110882003) (lf 882808887701962812) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 7674692308155511570480) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738707987) (lf 1080966174210916410) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559979) (lf 8486484160886587736122) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523604059) (lf 7674692288364302270476) (lf 8523604059) (lf 8523604059)) (node (lf 1720444884832075870) (lf 1153030369411907652) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1026919682161262724) (lf 1144039658738401380) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56630687883331) (lf 9371927891819419615318) (lf 56630687883331) (lf 56630687883331)) (node (lf 132506789404901) (lf 999887088273571862) (lf 132506789404901) (lf 132506789404901)) (lf 3359023))) (node (node (node (lf 1253511) (lf 3457393) (lf 1253511) (lf 1253511)) (node (lf 105015105904783) (lf 8412535051706494795828) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040845455) (lf 124809469231198) (lf 16040845455) (lf 16040845455)) (node (lf 132507191877809) (lf 120960775880796) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 981883680853491717) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 981884780365381686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1022431477776384068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 8560280138883256778800) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832328853) (lf 1135019265209892940) (lf 14832328853) (lf 14832328853)) (node (lf 8389107771) (lf 1026932871938080844) (lf 8389107771) (lf 8389107771)) (node (lf 23623090268) (lf 846764700405825550) (lf 23623090268) (lf 23623090268)) (node (lf 17249059068) (lf 999920078051590236) (lf 17249059068) (lf 17249059068))) (node (node (lf 8486285992611741450374) (lf 1144052852743716988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 9372026973210245202010) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 1153042460952985622) (lf 909411) (lf 909411)) (lf 3473723))) (node (node (node (lf 1812062219) (lf 3539321) (lf 1812062219) (lf 1812062219)) (node (lf 132503030849705) (lf 8043699249423435006004) (lf 132503030849705) (lf 132503030849705)) (node (lf 16174948553) (lf 1022418281623388198) (lf 16174948553) (lf 16174948553)) (node (lf 974965) (lf 7231952429390097743908) (lf 974965) (lf 974965))) (node (node (lf 12147925139) (lf 1144013270459334708) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322663) (lf 8486529194683838267446) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584816600607743361050) (lf 138003609223262) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 206716105719864) (lf 8191291218610912624696) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 990895282853200020) (lf 138547525812308) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 139650796044470) (lf 8855464088253328293964) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280612) (lf 140751985033230) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326217)) (node (node (lf 11879653543) (lf 9297978763947629002798) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 1022413881831981068) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 140750240301082) (lf 1859755) (lf 1859755)) (lf 3211591)))) (node (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 1080959575597416494) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344237589254090412032012) (lf 1022424877485293588) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 140749300826160) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961448974183116652550) (lf 810743599498428462) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 9298140896832749518900) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879316) (lf 124807321944120) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056419) (lf 8117504232420335550502) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 1144014369366392839) (lf 10805780631) (lf 10805780631)) (node (lf 101717040857256) (lf 1026922976333430842) (lf 101717040857256) (lf 101717040857256)) (node (lf 68725718605901) (lf 990879888347725836) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653533) (lf 1044953873423073340) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013854883) (lf 1135026961791287386) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 1135032458745249876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 999917874464931860) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359011))) (node (node (node (lf 1237127) (lf 3539301) (lf 1237127) (lf 1237127)) (node (lf 11142328842871013425166) (lf 9371972905825460846638) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8707854109071898083468) (lf 124805576917028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2089199) (lf 120959031050332) (lf 2089199) (lf 2089199))) (node (node (lf 10805715085) (lf 1135002772535476270) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 8486340043499488362550) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 1022431477239513148) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 8560136023695180660784) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111123) (lf 1144016568994218042) (lf 14698111123) (lf 14698111123)) (node (lf 105015911211163) (lf 8486529196882861523002) (lf 105015911211163) (lf 105015911211163)) (node (lf 1040479) (lf 1153024868095590412) (lf 1040479) (lf 1040479)) (node (lf 141304358887647) (lf 999917877686157380) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 56628003266595) (lf 1135033558995271782) (lf 56628003266595) (lf 56628003266595)) (node (lf 12027736550504451858438) (lf 9371981935014948159574) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 132506789404841) (lf 6936768487716607623190) (lf 132506789404841) (lf 132506789404841)) (lf 3375413))) (node (node (node (lf 1253509) (lf 3359091) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715651750) (lf 9371765743541136310324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159822) (lf 1022408385884373028) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 141303419347121) (lf 999920074293493852) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013723795) (lf 1026919680013271092) (lf 12013723795) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 1144014369366638646) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9076798001593970114710) (lf 1044959921273897028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 855787295641927736) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805747853) (lf 1144026463994478599) (lf 10805747853) (lf 10805747853)) (node (lf 8389107765) (lf 1144026463994544204) (lf 8389107765) (lf 8389107765)) (node (lf 1859683) (lf 990879888481943566) (lf 1859683) (lf 1859683)) (node (lf 3162371) (lf 140753059381352) (lf 3162371) (lf 3162371))) (node (node (lf 1384489) (lf 7527082325669036064814) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 9371981942711529554020) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 118757994479642) (lf 811051) (lf 811051)) (lf 3375425))) (node (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 1080961229026295952) (lf 9298077846437966217268) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1080978823225868432) (lf 124807321796646) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974947) (lf 8191201135623248773156) (lf 974947) (lf 974947))) (node (node (lf 5838675991) (lf 918834388602028086) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 8855473083357955145782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 17181638779) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007707) (lf 140751985377336) (lf 1007707) (lf 1007707))) (node (node (lf 1812127759) (lf 139647037456468) (lf 1812127759) (lf 1812127759)) (node (lf 175925887434800) (lf 9298194953222417596492) (lf 175925887434800) (lf 175925887434800)) (node (lf 128108474179749) (lf 738678309751390228) (lf 128108474179749) (lf 128108474179749)) (lf 3326221)) (node (node (lf 12416524453) (lf 8043618181331607306286) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 1022424876948422668) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 1153043560733065242) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p39817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ba847c6e30e8d423637d86d70e69414638486a905420a8c82885108ecb1d9443f50338dfe0fdc3089032a117085c2ff50898e12085c1b7864106821a743a750878fbe0e0a842c88d1031410e37f84f509e6176482150838e1208740a48346a1030f3c7b34fb58e123ed283fc6330e9941f637d861306ba09ac38b907b870641e643f88810fc141de83685fe905f1bec445888f0eda1d9443e881b20ed1da63b4882ea0ef13d427985d30cf61c4283ac0dd02251396297843a89c3138403684e48503081413d427d8502019c13e44dd90321db4428864c89af137434d84d6a0e718bc838c6fd0db21cca837c6350bfd41b62038403003d41ae37e871120d34094833c6fd0daa18ac399506584de1932831c56b0c760f3c37385a2a0c31d443a4505f86de1d2282ec3710e91416e0fd81f50b0941662b5856f03ad415e4248730908f1db442385e290431da441050358e1240d282ac8811035414e20590518812007a827c40107fa007a826c7311f773eec40d504b81120e44072801ea0931824445876d10a2411e13a864aa08b210c44850438d021cc2820c56d0ade007a39bc6fd0e6d1ff642c87fca07f192c81ec87f1102214a81cc26f207140ee7ba8850a073182480d864b0f6e22344285037890a146c278503586ca1cb2819c88f0eca206c445876d10fa147c388867b09e140c6313902f8dfa1cca816c2750c9940ae27584daa05315a4361861d0b09409e10b8262a04b405c44547678dfa1d9a421c8711085406e105901a86430c842f147bd841608ea3b3c20b0e72224c3b387bd04d608ea811c28d06594086091810aa03f122428447318dfa1cc280ec12f064d406e137823aa033206480bc88d10f9405642c87bc84831bf410982410e72404e3de88591125404606a80faa01f213c3ba500d853e1aac0708300a01700bc0fa819703690b5e174831c859b0b3434a82d6a01301040fb824903a9401e175832481b3036c06c86aaa00b0a541a0500382161bac086500185260c027b3c6e91ecd3ffe34e86a909a912fe25b84bf0d553ff6016812700e13fee0cb81b303621b1c1684ff9832e06ca3e9c3570fa5094e129833f033a087a7fbc4511fea0f44223838908693fd61f083e308693fce31d8ff187f617fa7f7c04103f201c27f6c3730c820dda7f5c15502b2360a7f4c3ff0bfd3f9e26784c90d553f96331847e9fc7010c1f380709fc339943238e549fbf38743a18e1e9fbb1c241bb4fdb8ad61c1437086aa9fb305340a882d49faf057c0b282d49fab0fc433185cc9f9f01047e74fd183ea3f427e9c12b03193f46020819703b13f3e0ec800700e11fd643c87f49f9b1bec3e887d90eda1da443e882109e613d433d85d30e313f2e34484f69f931c0c30e86c30e4d3f1e37e86d90e713f161f880709f87120c2564fc18c86118a7dfc88d0fa13ea67d485549f7b22344134fbb8eca223a7b4cf690a213e2e2b086bf0c1e3e2a7dcc30b07013ede14a82d48b0715a42c14fb586860d1434a85ed0e593ece37586aa9f630694134822c9f5f1c1c1ff850e9f5b1c0c31083ff0e5a1a4c28747e9912e0e0c3b5c76b0fd13eae09a83349f533dd44134fa7820606227d2c7070912152420285089f471c1c2448549080a14427d0c6bb0c260d7c3894f7f8dfa3e823e9c6fd1efe1db443e8f9f0fa61d944478fa18e6a1cdc33b85d10e253e7e197867d1f3d3e764478f9791021f4a7bfc6fd0fa2222c19786830e693c4e145832c892b12543598ba2892b12545a38f131f3a2f9c3818f7f15560a543628fa30bda0d1c7cb8fa09f473c4c7ce8be70e061d6c3934fa1828a2f3a7c5c1a70af13dfe5f4853f0d9a1bf439a888b0eda21ac7bf4f139f3a0d945f344959f3a2f9c5f486cd0a7e1bf439a888b0eda1f7c24a834b06ce2aac5edc313070112565f4853f0d9a1bf439a888f0eca1f4c24a8bdb0262083c1984bdb9f3a2f9c5ed875b1be52f6e38189b9026a2f3c2968f8b0e5a17ac30e86210a1e2f6c5be848f17460ebc290839d1e2512565f4853f0d9a1bf439a888f0eca21847ce8be70e061254098832b026a2f3c2968f8b0e5a17ac30e850f17b612042b0868a9f171c0c34984050a1d12565f4853f0d9a1bf439a8f9d17ce12547c58fa1069a2aaa7c5c88f0eca206c297852d16fa3e2c5e74fa18d8a1c0c7d0449597d214fc36686fd0e6a223c3b288610fa6222c3b6886b106a3e745f387030a2612547d0c75b0e51125636286c315562f6c5d1828b0ac21a2c19a86f5092a175415585789f3b3e742918ba29f3f0cc42ea87129f3b2fa4366853f0dfa3e7443e876d11161cd27cec6af17d21bf430987109f371bf440c881b0eda1d9443e888f0e2217443984f99826a084c7cc84f29f2f3e5c28a8ba29f331a2419a4f9797d23e5629f8f938d9a3e4637e87351f1f222c3b68f8d904e155a7c5c3f709e93e2637e8735111e1d9440d83f70c2a3e1c34284f09f0f1bf4317820b0e6621262f1888f06432204424431f864201ac18f4f8585360a840ec4f838da23e0635a8f7f86261bd27bec6ff090a14742784f7b8dfe04d41984f7984d618bc1bf87331eef1f7c7bac88d11153dce309835d0e2d3dc636c87349edf143c35483469edb148424e4f6b8a1e3da62478491003d3d9e2b5863d03a6168a7b2c6e50e9d171e032806b050917162e2806f0b8d) (ReplayFast.packedGroup 6 0x1e7240ac8311029202e418880a8fff20c43ff479b90621e6a41cc8591095209642c8856900f21c443747c390e21f0a3fdc871100d1fce43888388fbb1f743f947ef8fba1fea3d4c8250f511e8e41287a28ec321ec3b0479f90f61fba3afc8790ebd1a2e433868a8eef2194345477190be1a2a2f1c84d0bc506563cf819480a31ddc028476f8ee201423b1c76f00a100063b180008ec31d84000481b8a8a04d419786890dfa0cc42f086830bb61cc44478881103613e2196c70106590cd63808334865f1c0419743338e020cca388c6fb0e211c6637d87188e2f1bec38b44f58dfe13d227cc6ff09f113c637f84f089e71bfc27944f78dfe13da2bbc5610aed15e62b08578a04300fc810511b8e0a446a88cc56b2231455e2399156a29b186c8a6501f8e0e407a83fc70520fd42463829090a1c31534870508f8e0a423a801c03f2005416e2b4905aa02300b48085075807e41d2802c70920093fe60fa8ff884a7021c1294fd5840e3f520eac04103a9075e02081d683b301040ec41dd808207721e8c04307a11d2e382874a8e931c143a4474d8e0a1d323a3c7050e8d1d3e382874e9ecb1c147b241db8082076a0d9c02f03653e160208f848a1b1c1c286450b8e0e142a1a4c7090691144638385108a131c1c284450f8e0e143a7d6c5291f591ca63818728834715bc0d143938ada0e4a2d1c56b0b45043601f810c821f00fc0874113807e044a088c03f0221029e01e80a6812f00ac04b40fb805a03ea085c03f021516162b485848b1315a42c445a18ad616822cfc56b0b3d16762b5859c836300bc0d841b9805e06e20dac02f036906de01781b6875700c41d543a980620ea21d7c031075d0eb601883ac876300c41d843418e120d021a1c70906850d163848344868f1c241a34fa18df63e822c3c5690b0d162e2b4858a8e5b1c0c396472b8e061caa393c7030e4d1c963818724a2b31bec8ac5153805e454a85bc707216d41660209058a2e71abc378488b9116223443586f08ebf1d7c00049f593ea09ac8b94fe19fc2387a8bbc0a70106021604285fea2eb014407787850ee145ce2738ed2a2e3191c7a8516f84ea09ac523516d87a215b41c786aaa2d71aac0739164a2d317dc10e821b0d56459e245848d003d45962fb85f5011641028b1c013092545860be817700f6025a8afc62b0b294576122824305fd456e30781a70459456637f86fd17b11ce631686d50e71455e31a915587f6117a8a9c059001e06d28a8c03f00820c1a6eecd5b1b6205fc6ee514f9bc236d40bf8d5ea29b18d42398670a29718d423c8670a2933dd441a50bb8ac618b436e9148a1331adc109909890ff42ec43f51498382165284cc62f202f1bec80b47d1a1321f428a3c6b70c161c4e37d8712a28b06340ba51438a3e31ba8a0c7c50f6721643d9513f9d02366c1578ee8a27b00b40178c1d18ce0abc64d50a98c6a19b23dbd0a90f6d44ee7bb8380a273084c81147158df61c52789c2131e2544de318866ca19b0db488d50178e26405c86651358a821cc2899c8890ed60dfa834c6fb20d21c4a898c4b90d5544a60d39128a24f0a2c15a50d1a1a2449a897c29506c20b52896c2b5107720ec42c87c4a257083c1a79022a2531afc2b0860f04d6082c1ac8577045a20e443887b08f7b09ac3de512785120c2c16e51258be619c2891c1a718cd44860f08c84a2134424028511f8c6e085c1b58266a23b0174030827aa23718cc3a451198c62167a88bcfbf0fbd445642c883aa2271c14384824d06f1444631585928ee721a43b98050a1e743cc028510f8d6e182c2b082d305a206941a585770e26443641c88711105442e12481d68f1f21e43c748619102218434547758eea01423c2c87b0f0944263bd8770a20f441c28a851716b9441e5b88521172d1f2e43887caa20b1afc431c87110c61a2a3e0c8810f811e0643c8780a2070ddc12f5101908a1f5a87fc7050e0e15423bdc87b0ef543f61bc82fea1f704b40628070a1f3031c03850f7872a12724cbc997132a01c287acf970f911dd63ba80f1109e1e22879c77310d22002878c9b3136e01c2877c0bd00e143b67bb837ea1d704bc03850e9841e0d5c19850e79efa1ae42e98710a1cb0cc43ed84f8a1c70c1c17f80dd0242043280fc405203d4386383863f080a1d3c34d8508a1bf05440ae8e3ea1bb0a8c150904ea0bf1c14320905e8fb71f6c3f58822a1b71c1437086390e913ef63808f7090333ef440c50d98b8e435e062818ca12b42543a4481190e2204286ac5450e6d434e3f587daa1a31f34422c8591089433e135823ca17f42fc43e50cd91161f44399c6fd0e661a0c19650cb9052155a864cfbf10f9408e38090229f971c0409a8f7b065e17847e550c7890e14d427850c58e0204d429c84f4a187032423f90c180de0a1285fc88d0fa23dea3b6c8190eda209c2ac50bda08217fa85dc881105142e636a862b0e6142de2fa86a50a1d42d620285fea16709a41c15043905e410a858c6430bfd42be2e390ad84060c9a855c4d1060d42a644687dea14f11cc22e50a586ba428e1358382a1430fec21a509f8e123dac1a38f6f05420a8c829509d8c321d6a3cac8790f29403e80780509ed71c242fe821b043a3daa84dc487095d42663b687aca12f186c33550958d3a0d02849c6270e61212e42585e2a12318cc3a3506f880a)) (q (ReplayFast.packedGroup 6 0x2b6c8dc85490a9a2b9c58384e10d66484c582919d15a214842968f5aa4271b5c29992118a46483e2ab8829104e1d947ba87110ba21cc28dcd1b915e148367ba920b89e248162ec8730a37314cc8dc92091609478690286f0a37312148f0834b23060d945688ac107ee04d48dc52098a66432a903c39d0c1a1af4241849d1012200c88a87eb0aea481625692038b4a48061d9859ca3ff208427951fda04a1c4a8fdc63d0b3947e64058886a3ef0c7c1898efea3eb461c44351ed8e2647ae864832ea39f221c8e5c7690aad46ee30686bd090614841ce849d083a1ff440451b78d5e1b448e78f7d076620748f5859ca3671ac42439176a34718e437083e507e61672819cf7915b534060fd81d495ff415427849f59a0241ac8e58d0113ea41ac57f9191203e2c1c296852b21722c148198ad0a32f1ae48d049f5a0d634044fa806f15fe2bc48cb90b9160e46448db83f31eb9465e8358aff0d9e465a680d1b315ce3404582853315fe47b42a68b072172224440391a3237547ce30e86c30e4947b68d98d01160a27d403791b707e217141f983ed1ea23f2430e86c31e861c94297817115a210546a451bf86ca0dda8d9c53315fe153c2a48b0715e21b5485c91979122223c3fd880720aa1d9456d86b323d246fa680d1ed1a022c1c8d985509a0347b4573853313ea01bc0368069122e1c1431f854d15e246dc8cb83f10b8a3f8c1f98ad10ad2340430f83fb23e33eac22e480d901a21aa8f7c3f31e9147b656d8aff0a66148c8bf8b072172223c7bc854915e147ae40391e98b4a1bc28f3c6fd05161cc48f2c861111d478e18482cea37b18748de51e19f921c9c57c86210d7a2b448bbc39d22ed477e04080a6a3bb1d9443651db825e13aa8ecc6af0de9475e35885a90de5475610385cca19714647bc90caa3a7201c40e51d186c20d1a8e7c4871efa12b48e6c8111039471610b83409c1b38342c88e5aa38316a4871c60d21c545de28d9177108127d64fa91c12389472e2708f5ca38b41ac8e251c1a38227d403585cd236e153458391b3a3662bfa8e4d19b0a2e45ea8dbcae715e22b6c2708515236e3d7c7ad91c9160a3f240ae83651bf604d456051c995e214542438aff0db641ac7bc8d01101e076c25683b320b9471e29584349ef341543b28f789edb0e7424186bd1ed9470683589f5238247167ae812d1cc547068358aff13ea01ac2e6917f160e42e4447876520aa224440387fb238146ce56d906b217222543b48891100e1b3c35986f10b522be48d991c38a46155a8e0c54915e22b6c8dfc6cf0d66145424288410de23de424e8ad10b522c141ca862115f246f63618582a3772bfc57c86b1212b16a484a51b9841e3faa8c9c1511cb127d683589f52325466e28b83f710b14626320908ea19b145c87449f593ea462427491b7219a1534583919b23672c148d1c6c30c3a468a8cdd06b15fe42e444787650d5e46cc8d08ad0a19b13a4573906b15e2121c6808b050d861874392851323362b441fb917b09e134065788cfd1a02190c83591970a322b447ad83fb0c3e43342ff51b795fe2be42e285a91ebd433610b90cd15823c8409a815d1bf546d61458334a19b085c86651b395b6138c29191b18a563d6a8c4d06b15fe153c2a48b0715e242e44479055235e2c148cd918915a146be4478765235b1abc28c91ab8c261c428d4c575234f12748d2c80b1079468e2968724a34314948cfc6110e21467631085290e49466e5788adb09d614548ccc52f1eb541ae299853f0a7a2c1c8c88ae6a0671abc308903320d62bc4289901ea32f1abc8c0c6110a3e46048cad0190e21464e2758f5ca32318fc847518f8a2a15528c6c82920aa13ca8c5c52f0c421caa8c4c84115b5461e3b48554a30b148c2aa51838c4214bc3925181890e147c874c3f709e127d64fa90e922ff1b8c2a79060a2fb0eb421c517ba10a3e328bcc1fd037145de24e915f8ff62072888c4d9221f0374085510b8d661bc2874c4eb06f63cc2873c4d709aa123408550e58d7a438e1ce857493eb09f44fa50cd86ae2b02863c2130669425636d86f0a0c318fc3a3501b8136406a22dc5f108b5417675085911e9140de1c483d0a0371d7c3b14ffb8b521bc2420c3f710813fde37d910e9fd71c048724fab807a45da7cfd15121c53de637d90e69ed31c1c7b44f73805e3fea7b8c6fb1f3d3dbe37e8f789e271c1484a47678c5e1d9a120c62f048122360218ff691031c247b7487b8e023eaa43cc56322bd1ce637e873890e31c14866486f8e0a4172434c7011e25219e2b1911090cb0104885485f8e0243a242cc6ff218d215e37d8f7285af048416b484f8c52406a426c70520c1212e37e8f7090831bfc81b4837829e3faa198c701066115d62b0857481df009407745938ac6164a0d4c02703510e8601483a0873f00a41cf43a380520e8a048c0230121041601b8104813f00d404f41c38072070a0e2c039038903d601280f4838f00e40e340f3804a03ca078c02501e10eee01d83ba877b00ec1de43b980760ee21e0c03b07810efe01d83be8e6b1bf439a45958ac616523d7c8810f5d201644088049063220441b4771911a1dc20cac88d0329203644688408fd722344064797911a1e5a3d0c84f0f41000643480008f4f21a43d3478790d21e1a3e7c7eb0f9d1f1e3f587c68f6b1fac3da479d8fd6) (q (ReplayFast.packedGroup 6 0x4b4293dd04324f60a6c1b692a922de09f470a816925a549ee82185130f3a153c5e081030dbe426c933c5570fd6209a821d2f309da144c82192670aa249ec96b879ca4f7144c94f8b4f0db249ea933d04325e6144c933813525e9410e97992af2606410c09892a2a60f1a042ec84f0a5470a6c3ac92a31c8205a41a152a38a260dac357861320fa4a8c52450438a2613cc242904317554c0e957829b06da4c0c09883490be64c163ae92f8a6074bcc980c51324cd0b7e185828905bd4aa610b92a923894a7e09a929ea5a32254397855125fe42e4425873717ce1e7431792d0a5ff225444387370e6a174433b8710a5fb040c16f52fb86a23f3297cc6e506da1d2297bc5f306914bd68658b229ee30d447b8529f86a24a7a979d085104e4bc62898556a5df0a6c35552a38d9a4a8a96cc8231042434c44a92d8a58b121442092c509e545de2428a7d22ee2a927e3c6ff1f8d4bb63628fb6a5d71bfc27984f1026217741fb834716b62ddc14386bd10c14ba65d588410a5e2e0a973c63b0dce0f3c2ce52e5834e1afc2bb52e397562e0c5f192e1890a1af48bb52df8512218a96ec5e106694b5e96e9043026a2c8c7bc888f25ad4b765a78bab25b704d4960487b911e3e5c43d52d98e6e1cd42ed868306694b5e5a790b9092a0f3c7b38a0525ab18bc39b52d382a60d0a968c3cf1ece291a967c6b90e29407e36287269e27407c7898726a59b0c24180486f8dca190443752cb8d9e218a964c5d50e314b1e36386aaa58b04d458a52c3834e0ad2933d26709e54a461b6829b0dca4a443a452c1890a13ca95fc64106de1d3a95ec39d0af14aee1b0829523c24ada95cc36120094ade1b0927ca56b0a548b49004a55f4abc3ce52b386b63ee2958d1a10e2a0d6c53e52af8a26215c1ae88890ed64ab61878380a557085c82f89f50d3a4aa60ae8348a54f0c3c37a52a59f7613d2951c7112543409439a521f879e487a94fc28d1f9949ee7cd928d24f54a768b48346a06718ec819529b8c3e4a663638582a52f121408186df2136203c82a8861252b1774278527f8d76184c93f5293900a203a948c5f3069205741a0528f8d761ae45454fc796b63f1c53e528d826a2c8a945c103095d4a1e08e810a9f8f121436c82890d824a1c7e384f0a513070411d4fc78bb217748f28fc6a50f1b6440e882110c622542eb8fc6a50b411485d52838dce167a940c3df21e549fe1af8718a4fb0a541a1527b905e1cd293cc5e109e949de2d2859ea4eb04d419a85e1218949ce40386f4a4e301bc03584eaa4df040c36f926d890612ba935c6af234149a6081909aa4cf153c932c487090a2e2a931c1030dbe426a916c28d065d3f367e6832ea327048c08850bd817e10e20edc1f903b53c4e2f285ed1e25407e34686950e9217cc1a049f58c82085c789479d93ea464c3ce853915e214b480f41498292051c19f90bca3271e744fa919315a22b6c9168af10a4214b4930cf571cbe497e09684eb24af01a40c6522d8a42488a8c9c9f50c422b6c3ce922d15e20ffc294850d0a121a4c244872d09c2464a916c4850a2a155c414852f20aa495c27986c5245949762f084f8a4b709ac1bf525982560c9292bca5b063e0c4c78052558aae494e3b48874a4a3019423f524f852a0b42926c52b08fd492e91f887d1f7e217a924c11f0215407e29e901f15cd27d63ae89f4a48f1ae48d09019108149162e98710a4870d8c3965241828a427a91fc6b924311e763ce875b13e948f60a29226a4770d3c1078330a47305149125237900e1f5291ac3090de948ce241849ca4631b5c7c8479d8a9a1e72913c3ff0a56143a910c2950d55484e35c920ba39e1c528f0c347042e0dea3cecaf1244e1e743568af10dfe14cc4fa91e1160a1b143618a5b15b62be4242856122ee2b449098b070d9a0a9c40e889124150a9e3fd880710c6127c15386f4a1e743cc237479d95e214cc9108551244e2bc43ce8ad115b62c1c4208821112a42e424a86e7079e18ec2ce85a5242b1acc90a479d95e227d43ce8adaa45f223c3b28710a453182c35b87108f3b0fec583848524522c143ce922d8c4204d45608365245714bc396479d89e6208c41090850f3a2254413818b21721cdc2ac8099092a188c23283cf08b948a63858752a4432bc491092278a2a2b6a910caf10a664884568922315b548961b28fb4a44745ec420522193ea478458292138e86153c270852f1e554786578920915b546be366906ba42e21027cdc4851f3540ce1e7845893eb27d4819863b20d646645838adb0d663d7427083cf0dce16742d29214a33b0e341d451998dc218e43a3503393ea4674349868d0c7614cc8198b050d862b6c57c9199160e1b348d78549080a2b9c27091e10a26143c0a283771e6147869038f5b0a522b428d7c9f5233a40cc58286c315f2466456d86ad0d1a18ec2998af10aa2121428a9177079e2b442ce85a303f614bc2e783f31eb5466656d85330a9e153457384e115e246cc28a919915a140ce4fa919d0d5a14cc8198b07235e2bc42a48ae724262b6a819c6ad0d1a18ec299854f0a9a2b9c57884870da21464819880f10da478290fc5a50b394876447921b8eca4866309835d0e25485e41088950e69481614386c110c53e6e35c851d1ef23e6c278888f2409485636686f1237321ac7ba8734a35f1b348d78734a33b) (ReplayFast.packedGroup 6 0x186c23983fb0b1a08f42539037087210d40218635265a4ca422f80790a5e1d5c382873d0bfe029c34886a7049a4c948b653298c3611cc1fd858d047a129c81b932908694cb61fd861b08e618d40348067016e030422f866f26574c3c2e5531b8c3611cc1fd858d047a129c81b84350c6a4c6c22f93298e8614bc3ab532780ce0194193532587ce19ba98fc71b0ead4c6e30d847307f6163411e84a7206e10e42fb85fb0c6a02dc98f4ff5890e120c5cc4843a06e010c10383e70b961b1c98d423d808616341fd861b08e618d47fa866f0b4a081c1f385cb0ad24c3c22f88430e0a1d4439e85ff0106095c97986c7047a40dc98dd16d057a162a11ed3210106095c97986c70412026402183b307f648bc18484d92636120410d81990d9e162c1ca80a7016e10ec289823d0d5e1bcc439886d108a1d942c985d10e2108f69928b25069e08f2992c6cf0d661bcc991c86d100a127211ec23d14414c86174812106491ede30986b90e2508f6316826b047a1edc1bf52f3864e0194053484388e618d430d8ff50cde0fec2c683e7040e172c987845f0ad2010c91786ed05d60b8c42187030d864bcc2ff916904ae0de2433c6b30d6a2a3a421c58d040e0f9c2e586ed05d20bac1d985a510ce0fec987845f0ad20c2442193230bfe095c99053238b1a1c2435084d9206e2ccc21a86af0d9e0d4428986f323ba1c52990d04506f14c6e8b384d8a08b020c2fd82e305d6010c91780a700ca02dc19384390d8e45a481b48438766219c04c8bc509b21a842ff820904ae292c135884290cf1b54833904510cd210e316823d0f76210c36785928ddb0fec987845f0ad2010c917831f064a1b1c03281210dda4c6c34e86a909b14c6e98d86970bfe4c7e12b8faaa63b039c00f531b89b21a842ff825722d20dd2376c31f0d8e40dc376858b057a4bcc3ab530f8ad20fec3a187570e061b0c2ff930f063e4c6c81b86ed0b160af4979531b9fce0cec1bb530f8e060bac98750078e060c94803930f85c63f9c9794ff58b1a11cc30d83fb245e18d433282031fea01a403280bb01820c94803845f08720b8c3a1903707121d5c97d8703261e0eb27fac58d0c3611cc31a8ff507f61c143a1873d08be4c461269311206e10e498cc079014d4c5e0368324a06f0f8481b53118406010c1fd922f078a01c409084d90d261aa43529310a62b201c4484ff584060fec30d86350eae1c0c7fa831f064a1b1409393130ade15a4353837706c606cc16a53138bfe4ac6122827a9feb1d5c101804308e6186c1fd922f25620c6c038852f1fe94ac617182eb0eae163410184730c360fec31a832700da4bcc1e492fb0a5e4ac2988cfe7251e117a987c0430ad216147f385ff0d56066422f808322cd4ac61e4870307f610d4947845f25623f9a97dc71b0d860eb421a52f38e06010c8b690370e3610d2958c56907594a3e12680bb04f548be018802b08713e3e173824903b529067c7852b0a5a13f42898a4125e648bc9878513251e4ac443e8f7510964bec968879ca45f144c14a8361068e085c917930fa4622f02917c5130c261abc91792faa5e715247c752919f521cda520cf8f0a5a4a44520851317da472c979530d8e120a6c7d952fba5aa4bea8bbc29b22ed4bee8468a28a59b047c08852ab8c7607442d14f8f94824a442898f8f25f54a46955852d252135660bf8d58a5271b141b182950e4e17b41a352919482144c5ca92910e761d0c35985571056204440392cd0a9e2eca948ca41255614bc5b78b9506ca144c9488fc90f3a2f2435e839d0a9e2ecc24181030dbe12bc949849ca6131ebc3f052ab8a9a4aaa966c6d109064a2c96684aea6070a6c18052cd8f3a1bd407e829b25994aae520851317aa153c955874326062ecc289879d02064c2495b8a9d2617215c959d07925654c260a990751b5d4aae289907d14660dbc9555267a4ce49b2981d2d120fa28ca980c21725714a36946872320854bee5eb85512172212c39b8bcf0f3a18bc1e78f6714654bce443851325fe2f5c2958bab232e2e0a975c36f042e417c34e8348a5d31abc38a52c58c7e4be2946c29b06da4bdc97c50e586860d1434e85f30e91410e14d836d068529062899043148214bc97990e5258a4a32971c60d25794b4e145834d065d4a5e0328282a2ef0dac7e3c217069129068bb904309da144c2a8852f06ca290497492970eb63f1c3935297a1ca04c41b28695068e085c969862f243f3e3c39b4fc79f92439409885ed068e0a6c14a82a10f3a06dc7e38841173a2a2c0d383591d01439627a84f307ee12145ad4a418eb6208444a881f222a0d942978fc925c6212c39b90b90e6a1e742e886230c5e1b2c96890e5243e29028bdc6cd0e690b7e08186df05bd27d61b789f4a2ef410c289917705360db41b28343026245ec9805177a0861bfc289879d25e64c04098852f06ca45dc3a18343050e153c93284f107ee2d6c5b286b3252d45de37f8fc90a9e499427883f716b62d945bb81030dbe1af484d9297101e0a2497591770bda407a97ac82b0aad4b5e8b48340a1cb28ec50f90e514254b4e50f922314254b4614d836b25514abe0e98306a54704d497d529f8c221c5a93dc0dd0219410e28992f3208649ec5a68135218a13cc2f085d90d021a2424383351782434c2a788970e622fb293dd04309da144c93d8bed2396)))) (q (q (ReplayFast.packedGroup 6 0x183c18981a726e94efe0fe827aa77b0a4c3758300a7774dc437853b9872a46a29dbc6f1101a164a9dac5390aad4ece064827aa76340bc2ed832ca75f1bcc9d6c80710a94eae13a822ca24f0c4c89353a985360d02823c609208d4e9e20e84650cd54e962db86310cd54e8e319908ea7431044118539fa62a40ba9ced19d07520e2426a539ba22a207a3ffc575083a1ffc41e5399840206e29cbc3ed07614e561448770a727189c9925391841e4c7a9c7d01909e54e36187912b2717445c1bf53898e0a1b949c3c2930d554e1613a837ea707083c19653818dd21aaa9bfc19703a94df61ca843ca6f7224c4489115100e15dc37991e3834a478a9bcc69d059d4dae9b58892906320c442946ed8dda22429bbc5b126eb15dc9b886f2a6e716c42ba5371906221b29b7c12d26db031c0c6536b904a192a9b4c6bb06aa1c4a9b3d03b0e614ad638492b4a6cb148c35c8710a6c73fcc1e8410f821e4d8607080df0d554d7e31e825ea67b048c99e443f8bca17c421c4437887e17ac21b478d8542086c1a340f187aa0e1c078878d073d3fc61d683a90c3e3fc29aec5ed0bfa10ea329c3f108fe196c32985fea6b70b0c07d535987e6172c2c585cd26a7185c2e544618d8e162a22dc45b08c145c631c874e9db73b6c8b88e628eff0e7c3ee877ea2e309d48b8519180de4c5a82ed05d1ebd45c676d91910c8a45c49a98d63030606146f28db920ea0374437810d252f01ac94b53538c8a09f4320824d0e9945c676d8e1e9df304b40c64edba6a6466476d935b26b245c4437816902a63be40c6811f1bf606046ea4ef98c8a01a403380c50b9a496477c5171a6b64d4c8cc864526ba01a403380c50b9a3b4c8b88f5ea6bb4d6c76d935323324d549ac8645031a3f4c0b4806b0b9a0a0c77ccf5f1da6191c78c837d1df14d6e8c884e0a4af04b492b93509db7191413a90d91db54d667a885531eb5455631f9154a6af17942f8843aa6a7464432280c7031a01b40358275050a4d4a9aac06d03194d4e9a88ed28f1b1f743c65351825a13a29a7cfbf0fbe0e029a6c0c5050601ac0c6503f8c0a40fa9a5c06f05054d2616c8103259a37529a3c6e90c7a074c2cf53458d8a1cb29a1c429086617fa182c1eb004e00dc08c900e85fb0c1434e82fca6830fec21d446f816e11ba071c0e30d554cfe2be81b4a67b1314086533b87a613aa99cc57f07594cde21583a8a66b0344078478b8f461e2a999c2db031e0712996c3cf08e6173204fc073013d1cce7ba8fbf0e654cae3f087df1f2e3dd439953298d4e1a6418153258e0219fc41c87d711261cca33fc67f0d0e4c7e817930f9f3a0cb281fd03f0e214bce16a917d83fe06ca636c28906160ad2421c0c51fa5166e2bf83b08b2f0d641a78a6e88df01e404b423d847a1c0c3828756847b11cc31a861b07f6165c22f846f0bfe020c12b823d261e10ea19dc5230a322e4a11ec63508e60fec2cb845f0c3611bc2ff825708b2166c337820707ce45f42e5833b18da020c990823d25e6210c989c48909b14c465968351177931b6175873d06e908f6289863508e6186c1fd859708b2117c2cd866f040e0f9c23785ff22fa172c19d82570412169411e837906121d446368a4317a209ac822c5391da131b6636907d140531b61a886af18da1c52376c8070de50cee12b804307f648bc822833b063e1bb4363873d22d245b28bec63508e60fec2cb845f0c3611bc2ff8257010611642cd866f07ce0f2c2db917d261f02dc0534815902a21d2984c48709062e5a97dc6d10a6a12b2803c5d1205d3f763b8886a9f1f4c241bf4c83a21a15d2636c88310fa201c7df86f30d2f1a0c196459b8c6a11cc1fd859708be186c23791128b2f11bc30d84730c6a165c337911308e618d41fd845d08e618d430d85970cde080c3a1846f07f6166c34b832500ca3f74989469785d60b9c88c459b84061d0c1fd87570e0617fc1228697261e166a34bc06904f5166e1fd87430eae1c0c101859b263e401c03293128b370fec446843507920eb22cbc3fb0c3611cc31a82070d2e11741f3932b08e60fec31a869708ba0f9c332846f079e0f2c2cb859b07f618d43a1861b18da0de438485ff066e0cfc3ab8fad0aa131b623983fb0c6a117402187430c3648bc1308219042e08542fd801f06ee0a7c63686ab09221542636c4730c360fec97d87569827078c0e346978e8611bc1fd861b0c6a11546098c6d0b461a5c37485ff04ae0dea636c2e704b20dea609c74308de11cc30d83fb0c6a4c92237c3fb0c3611cc31a856b0ad21a9434c846f040e172c1f3932d08b111be11e84730c3618d4322866f0ad63e3c994931108dd200609382d488df080c2b4856f081a33ac6418cf90072079c1ef8c13015e11bc40087a7036631b4013818f0ee6071408a82d906494cc62b4856d08720f841d653118d321a7c2b583fb08aa02ec988532984060fec947845c847b11cc30d83fb0c6a163411e845d08b24ca42b486a50d324cb43378203251d4cbe6718c830b2233e2996c743040e172c99083ed09b610d43ab85290aa14ca623983fb0c6a08f422e84590e86163430d91130cde4c9699287030ead4c961038743007a48bc2ff808304ae029c1bd837900d2019405b82eb05c60cdc19f85cb064e10ec363929d0d5613ec2a85113817609348898faaa6370ba4088423da636) (q (ReplayFast.packedGroup 6 0x53eaa54c201295106d610081b4a9c30d9ca7054d186c6534299fc201267d521e08e9486a8c71b8ca314e7f8c0639fa9adc12726b54e9630b93a4a5571ba4955409f8156027aa8bc1fd03654c6e090931a90f31b5443c486583ee2192426c633109921c63728870a6ff07d49bf53fd87c24ff2a8ac3eb283545c637091709ff300bc7fc55138dc23402424c5631092419aa88c34d04de542aa87c36d2751539e14c94e6aa1b0c3c37951278d6a449aa85d38b28d1542686988890e29541e7df832caa0b0ffc295850caa0752742ce55018ba2175498f54ff8dd2168aa7ec63922e213442d150ab9ece074c85550eb840643aaa7dc1fd050953e61f88667040a173aa7bc8610f920b72804c2e7201152a61f694a8a53306c494c81b2a9eb01bc034827b0c6e0a1212dc21904b60212a79c5eb08bd53c6321845c8b370fb42cd41b58afe06d2a77c0bb23bd53b62f985fd08c553ae12b85fe885f030c2174fc5840a3f12a74c089010e17faa73c297003d53961c49336a1f318d41fd861b0bfd051e0a3801ea1eb047c87c42e1851a0b8487a832ca2371b8c88d52218e124882a71c35b0626451c8ee91d6a71b0d3c9c654e18a5e4d12a6fc141027a4102a6ec61b07f6455ca6dc25129b302ec7d554d78a4e48caa6ac5230dea1a0424e54d384ea486481e864c84cb09bc325425d84ca17cc12e54058c3a5012a68d0050d8a533e2f6872ca8a7047ca29810d09221422a66d1150af1532e14d91c4a8a7047ca29927b0a1d5326244854b0a11531e318859ca98b134408654c382420ba408554c187123fc2a5fc6170b0910be2178096a97b01fc1e840e381ca038aa5cc073297152ee0358067031952e60558090a96f0f9403854b58fde0142a59c3e9085e0ea21dfc7630fea0efaa58c3e5025a12f4271510980ea02cc8849498a95f196c2e754ad825a13aaa55c3f309d54e0600c81d503ae0a7c9c054a98afe172aa53c12f06455296097832487730e1c1dc54a387da0eb2a50c12f293f0fcc27352c785264b1aa4ec38907c20ea2a4dc3eb09c5526605984150121525e03a8090a92b1b8c2a7946aa927081c0385491825a02e40c6548f8c2e19b2a46c1851ac9522e9b0810ca9130bc417c86aaa90f035408642e385d60b8c355548584023f8aa41c005001a01c2162c003001601c215ec2c5057a1aaaa40c419012151fe032947d80d213aaa3dd36128a951e61c583aa9fcb0fc47f25477840e172a03fc63b0b3d01f603e807f0bfd51c62609470a8eb0fbc09184c109c54ce61f69338a7e707d49f9547380ce01bc04b801707511dd60128774a8e3048c93d546f888a113c2ff546d87de11faa35c63f0e9d51a61a68868a8cf1b4424186b30dea21ac3f584b0a8cb1abc38954638a9e4afa399c20f0e65518636c830b21da40baa2fc38d075d441ea2f91070a4614945aa545f8a32441a128c24704a217faa2ec0c3085201fc04b545b81a20abc0775459803a0f2c0eb54578afa402aa2ac12309820432a29c4cb01c20432a28c0dd2041513e0eb8015014d51360f0818f0351512e10381ff0b09512630d843c9f8b03247e2533787d24cdaa23c0812081511601f80412651306660b8c6319360acc60c54438c8e3142a20c7830fea0eeaa1fc5ab173550f602d805709d550ee1f78458a8731dac1c254379352419c4db5435825e50ce1f784eaa86315ac2d885a916fa0e745d1542f8ad215ac55185ab154950b60739040a24350b466f83db19dd317e62f912118e14c6633285c4816f02dc98c4c1d825213aa60bd42f183a0aac60b542f855a0abc6334801863e20041924c5f83da079c62f542d87be0f7466b542ba62a419a07ac76f0f0a03d2642c2c3281931d663a8c9503c6321263ac1f103ce31d2a0cc3e5283150a6036806f064d509e5ac85a916ad509655285a91555508e2b4856b040e172c0368326a81b15a42b7940c99473efc3df4bf99946328420a8bf8a84315cc626541f82421a6435284db088e1362a0ec7430eb546a6306839d2351506e2b4856d075950662b5856d097a0f42a0bc30906fd434636e90bb03824342a0ac3e90755504e6388c25055e32b2a08c3e90759503e2b4856b00b601642e4540d83fe06d2a05cc45187e0abc60a54099046434c19754078ea24242a02c6c30e59500e0a1813f003d445e88b8382a803189c366902ea7ff17942f68262a7fb0e241d653fb824613141f284e6a7f3101422f53f7a6c2042a269c4cd09a61aaa9fac1f903b1404608e9010a7e7065c0d852fb890e4bea150c2a104360d02680c5a31a0216729b9c58b0402160a73fc6b126e534ee69d8e7f044e3af29f8c0c1019210e285ec0c721794fbe30d847d017e10ea84fc1450a56427a330c0b923bd195e33086570bfd41463549050a7db17f410d821d1ed14fae425830f24e622429f4c36d1ec91ffe1ce87fea7cf0fec2399032a7cb0ffc28453e38c32407e1b1901ea7c321ac37a4675a3fa1cc2339c6750bca19ca9efc11f02194f7635484fb0a063dac1a453dba4324f6681e9046a7af1c449ead1dd0de14f4e37292eea7a30f3c97393c709be168c81081fb003207529e7c54b0e9d4f369d68648a797048408850518a22102c82853c9891213529e3c3cf0dce135289ac6d722694f16281909ea78716c43784ff38ad63fca977c70925dd4f063a88726a6eb) (ReplayFast.packedGroup 6 0x217a7e5c51d1f9558fe189830f14b558f609884f2ac7709f4b1b8eb2ac7309ac4f2563784d628cab1ac13109ed58ce0cb81d6ac6318e493b562f8dc64f22b16c63f27d1587eb0f9218ac571764210562981a203bab13c5ab0d9e1bcab12c61f0b0d588e4fe92e714054bde14d836d25ee4fa2b0fc8890ed6587ab10c36d2751587e1ae9384aab30a74aac561d8432085400f561b81d2127a893c213066108c630791150f6620ec1188395011a10da41dc60f0ae91dde24e880b0eed15e630a834d0d66069c1ce9127107615e2b0ccf730599585e24486aaac2b42147df8fcaa6bf00741d39372a3ab42bca25832723aa4d7c0908219042a4abc14fc29f003d584e35995feab23182488a87b3104a39fc1188651072a0234ac85611841e0d341169141224d55ceab99046ac1f4d1c5e9559b8d66566aaf7c6b32c1d577e35995ee8f8f1acc3e382b70936577c37c47c78d661f1ab07c8070df11f1e3e388770df142d632190b4ac1b0e7473f560b875a10dab04c1d305fd581e10c801eac0b1ba40e983028f6b16c43da5563a68e558c7b356038c425382b00c683065d35167a584151a8957fe36886f0abfb01b441fc06b0b9d1ed63048577107e1fcc3da8855045a176c32555fb8f6608c2afcc39526ef119421a512d8c12069c2d893770aee1a0c89655f7869e4e2c9c145dd8bba218aafac5c72b5149de3149015104a213c93b9046abe718942d5957aabe34054412823b0c9649de0dd9276abdf158c3679576abdb18e4370859ea4e71acc93955ab8a3656aa7f5c1351fd556e6adc8d94abd709d49c655e984ea0e0aaf3d34f2459579610a81cf034555e6abc814aabc74b9c59855e18d660e74aaa95dfa6e239faaeec64106e23d92aedc0950126029aaecc4050a19575e207864caba31184ae88584abab0e34ae855d38da212baae8c3ed0751573e31485b1208d5736869923aab973e5c91d55c98036052aae3c1cf2b813fa630d8fe8ab8b069c5f252df8da64b7aae1d49d0b0d57063739118ab7f01ac032827aab7b030404b4e398c2e11826d8c20304f5356e6ad81851b6136b66d981851ab9355e6ab8dad030a38e2addc0dd298556e677d849b1de5357e6af8db5030a397a6aace2b1b5606146aa4dd99bb238ac0c08daa8b2b07042ca55b780ce019419255758b56192a6f3c30f2ae913be6f38eaf09de3ab2adac36f042e0d12ad9d3ed20a20d1aad8c50b0a1a1aa42fe8346ab5f0d641898ea2ab5b1a6c2884fc786de3f1aa7bc5630dba0704a7b55ab890a56aa9bbc60326ed56ae1fb84f69063180c2d88e7f1062192aad4c2030649569e1bf876b10ed56961f685cea99f533c1a355a38c52192aad0c1ad003d532e1b594caab3f4dccac083a8ab3b0e2c1d451e1a3c20d0aacdc6d10de956662d281a50b09565e09480faab2b010c1e6801eab2707e40eb556d9ff2097c13381fd2ad956462328436ab1f190c12f51f18be617dc2fe91f0a6bf074c9af558d840a0a12ac5c27504d62922957c6e9255d56262d58bdeab0f0c4c1878a5e8b7716ec0fe858487230e442494599a7e616642c241c983924fccac2c5cd0b09560e2738123025e0bf2ac0d37300de0fb40d88584a7534ea42f98f648b2b1b3c31285ab0b2a2034379557f8c1208c2827c437087600c4827557d8dca51aaabdd047275a5432abcc017092555de37f848510c155d61898a5caae74eb43785571864a0b4aab7c2672adb02ec142556ba7da41441a453738b164dcc0d855698a8e4232ab3c5450e692bfe89a84870a822bfc4474847908e2142ab2c5b10c0644543d988251cfe08c420a8650aac7081c1f385ce8f9b0b7411d90150f994de63469378aac3074c374934705fe169418486f2aabf1694325555d842e40129b5c26f26d5556e35b955b275a5552aadc5b104c905261ff861b0291556610a81cd0345555e30586b70aed55562d8950caaa70ffc28650538d520a64829851084cb18a41325551aa96500c285850d0922553e205801eaa9b07440d1554b891e1024284550d8da65432aa4c02f00c200b402f83250599551e40082ceaa8b00741c79512aa8716c4376c6ed280155063c681b2aa7f1864426868d0e4d54f610385cea6d7189c30194010b624daaa9dc34d034e4e0c6519126aa731f449c154618c4e0d6413a9460aa6f0d64135820b22b554d697c85f32a1d54ce1a88213228e432481150bb8b5242eaa83c87d0bb6541aa98c545026a1cdc39a85db0bb21a047f5552f8e264094425552d8c5e09bc3f48736aa5718343018b5aa75f4ebc32555298c1e1afc2d8951f26e24b92a93ca8507ee29caa92c35f041609b47d0915b2a471ed444451fda3fa40baa90c54517294e0e1458353270550fe2d8943eaa3f0c3436986f2a53b1c2494e52d78e124b5a0a4c7090291212637e8848a9830f84a6053eb8d9a4faa9bac6bf26e94cb61f3932caa3b148c90952318a7648c2945c6df251545a63849168a2db010c8b64f998e023e62a85c34d2a15535e35c94d6a9a71814a6942658c0a0992399c34f0e654e0682c9380a6b3081c9ac53c589f64f1233fc5d70cfd4cc63109330aa3714d486550398c5240e27b9c1f51ee5544e31c9512aa33189c83854fd8dc653f287ac03f21e9516e08d945aa58f15a49634a418a6629027bcc51d1ef1475e36791d6832b159c0ca54fb8182))) (q (ReplayFast.packedGroup 6 0xdc40e98f6721564abc17f83b316c203f4184946690bb18241a786e514222174507556dabd62b2a8f1cad10eba3c243598b6b2bd62b2c8f18a77069a0c4c89651e396d6180c2d886b30d8a0d9c14991e3105621545e78a0f0c8257741b885332ada4bc4396556d96d616c430186c50526478c42a8bcf141e17b4ab682cf2ae6558c5b651e38fe6201c2bb91e30df1568e14980f906360b42508c6b30b4a16ac2c18585072a52740d2849d10121ecca468a11042609bc1a786090459523631c859c9e13145429c93b51052415496d485d90ba2f3a42dcbcf2d6e216a5e7c26f2b4515e6568875d0e0a5aec29096af179e5b3c37295dd06e215e41a7861d0d8615a42998557105643dc1848313201a2a741b3900128aa3c2a2bccbcf0eba2b44b5796cf06e22f241ce834f0af22a741b38f091e1636fe1f583b0979f2b44b5785210eba1c1451996cf0dca2f3c2b486c30c3a5b2454e836705264b1c13e9637069e3ae475984e1097e51fc3a084bb1d7a3eaca468dbe979f28cc5e496d1153a0d9cb69856b179e171413e96370b523252b69c39d0c1a1b9429086b32da22a7436282932712120424e88090ff6445441590e3257a155c2d285a9034a14cc5e782cf22e218e4173859eada30d34189934f28d15b3e35996cd95e24a9cb65c86d1f2e44aab64c31328d243dc3ea56bb95a21484234834f04ea5aeab63c82510595b16240961aad871f8c1c056bb8aba0e0c3b58832aae718942d586cf2ae5217642e96438ed6590ab58d347178d5aa629086b32c1a16c4b5491150d0221cc378569586265442b44c54f09c156ae2a795dc9d8f12fc2704ad18eba1acc56896891d8e2c54587848524462ad49da882d105620943fd8807093a0e54ad586f1208e584c36786230c522c3458989f9079e074ca7f55ab8b4a16c48de8b10a4471acc7b9c6d3061e5aea763cad12d123b1c9118b389d8f2b44b44860708d23b1c13a8f73157656ac42d87690ab956ae32686510c4a18a42d28b37268e27fa7b9c6b30da60c3c37a88072d293b1e568968924452b463ae836515a21b94a65950f20860db413e85ed0bee086c10e8131275214ccad58f731d8e2dbc509851504d65ac27b9c29b22a204f41b286c3280a4bbc8d292d70a263dca763d6bf16d609d42d88ec31d8e3854b60c12d29555afe28a9691ad3e4b02ad5c5330536454409e813106ca532c29095ab0d86501497791a525ae3dce0ab801f1f3e0e342c58f7306125a42ad5c5210a6609f4ad596af2c6e5ac65208ec4ab57148430384690aaa20b44149115104a4154b0695ab145e4bb613586290c994696018802f0b152b463ae83652d624694361861d280a144cb5f8ad125da2dbab5fc365280a144c30e86c32d7e2b2c13a830f21ee1f8c1c256bf86ca5014289861d0d861acc24292ed2d7e0c241898a4f052a0b44074849f0ff65a6ab5fc365280a144cb5ec61d0d865a4a976c30f2d25469635991a515a22dbc369830f0a2a5aea8d2c3650d6646945658b6b0da616c49ba957b14ee18a4b598a0ea34b0d9435984850a2a4bb41848313061e293c56686c5052a493c30485b1059e03a40d2849f234a15da976c515090a0d9435996bd159a18242d886f910e621b488a88050aee4b9424f81a5149e03a497656bd8a2a1acc36996bb8dea5ae643a96b78ed24ed2b5ac35922595ab62b496acab435684ae856b386de5572b58c75d06ca1484b5886c30c3a5014b5796b315e20c3c87b87e314824224b1b8384ad671d741b296b10d865014b5796b306120c4c1878a55121a244414a924f04ea055c0b191d1256e3f1c39e827d22d2138470c56b38eba1874361852121ee5a52b58c52106ca1accb5796b115e22f24369830f0c2a0e7437a887310da445440292bd094a06940d380e925da2a72b58c4692d660c3cb5856b38c0e2bb413a960d0b621fcc42a8650ad6311a430385210d661b4caf086f510e621d413a88250ed219342aa86290a66422451756af8a42488ab56d221052a122c94e95d1028206b48b356ab8dc61352b54c6b3073a469cb0656a78df21bd42d886d315795a9643b96a38ed60e02911c53924455a8640c8840ad3f421441393b4ad3b02e47d5569b90564ed2b4cc5a525cd5a5e29c90ccad2b11a4415855cad2714e4b48d2f521ef1acc3fd88070df21bd42d2868121ee160ab47c53925c14a9e36992a6ad1b0c4c1878a4cad1750a48ed56898a42145458744dd84de18a426e56879aaa1d0c7114e318906127a68acd151c66105471855d38906574a925c13124955a161ff843aad07051410b91d0abf7184c90c826b041657ec4425681828a0d840bc567f9f7e4e0ab3ec5b7268d4b2e2b192ca9f633ec42c2567bac2659e6b27849cacef16a45c056758ff61ae4b39c39d093959c692d8a36acdf220c90c566d8c6e0deab35c6eb22d159a609090acaccf52742c15665a03248a2b31c5270a3a2dcab30d0530bea1aaa829c29720a5597e31d859cacbb539c35546878bbe1a1c196565b8ebe1de2b2cc61f0871595e015802d02e9595628e92c0a3a30a548e856538d26143ab28ce3f067238da9d5c20b27554bf636f92fcac9f16941ca8582ac9b0c2cb0f564b8236127ab24caf12bba28cab23d0c924311e2e3c580ee9f973efc84283511f95591602080430b45590e1378382aaeb1894aba56418262) (q (ReplayFast.packedGroup 6 0x514a825693826a15143e9433184120cc2b24c52b1f4958fe3ad9362ac770d647b74f8f86b254dc1358f8ea76304d491d467f8d9a19fa345c7d52761177e2ef868b10c6434c9d8c89127615876ae5888e8cff0c4c939961c8bbf177c33f561d869a0c4cb61550986c2532a434d50910d1581e31b908aabef184c1ae91fcabdf0fac27555cf83ee09eaac8c1831ad954d6a6e914caa53186c018802b179d3eb61b281451f5954463828641211553f60a292b6a9c30ffc29594c8a8cf09bc81f534b80d24d2a9d6c54d20c14ea61b78ef0a6c718849b1538586c254d29bec26f04fa3b4a84fc361213d4d8e29783650e554d7e83c8380a64705147b5508f8a96423a93bcf251ada06146e546879f2e1c041a6828b0d0e21828eac5b70cdd468e2a695dca1ef0ffc2959227216e402e24784912c3a17fa781c61b08e64d02763c0950126029c22e4ec5852a0d845684eada0f24862736c35d24b532ae3599323254d2f3e2398a3387f610e23e3c0fd0f8d216e1f483b08f8f0c2480045bba87221da2dcc3632d6515e618490f683931d7438285790c4214bca7081c90b721b0c9af940506ca216c16c86e50f8e0c4c5e78b391d5a28cc2dd9648979f0c4c9be485b8d660c7cb1f87c710b65b3459c485b8d661bfc2428515195644b43ce45b98c42538429785b910b61f1c1898bcf0a2a3c0c7848e6c9d5b09aca854e6d8b4a1b945a085a9034e2d1c31c93470b3e281413e900b04d639b25e7cead1671216e1b2904306da532c09893a90a66216cb5f83592c75216e13e8a9d2c72145476247c7953a3c2453645b98c42538429785b910b61f1c5e78eadaa762f225e7c31f0d66121428a8bcf0f39216e31094e12c7e0c7c29783650e5a1a54568827d06b23b9475185152c6d1f1e3598b4115822ce42b086ff090a44b22dcd63f063e2a7455285151e063bec2d285a909c24b9c55541c98eba1884a70852f0d661f1c361940506960d9442d81c90c1209d42dc83132c2206942c285a52b4e1be22dcc6b326be55cc372834b234a15a43828ead06123b1c1b8900d1e12237454d934703a616e47b34ec78d6655cc13a86e51e122a6c4f1863924ee1f941c14ead8dca4d7c3828ead2bba16ee1b885bb1d8d3ab613a827d1d5a1454a944ead9536278c31c93848b77512c8ea8057064d072642d91a50e0a1acc9b1831304ea55cc756827d215e171c32095dd06e2072477d8515125e2cdc2dd934703a60a147e280bb012a4d741334eada75a3aac7568515166e468c275812d1c214eb6a25968b064e04ac70c537d8a2a5a4a9b1c7050d66299c13a9573090a145453583fb1fe608249da882d10561ecc3fd957f093a02349be4ec79dd607262b484e11d8e130425e829d05fa3d9cac081c8a3ab4694a25942923aa0c9c2c2812127e606c414e83068b7316e417e82ff29fa0a74b039362a70b09d41bf9377a4ee1f928f1c0e329d2052a42dc85b0626519c18986b323c62aecb5292a6a3c70c4c28a90f726ed44b68f192a690b7216c78495eb14a9216e18f86b32d1a299c13a95730a2a29ac7568efb0b8e1384418d4ab25cd1f1e3ae862129c2216c41887c71e122a64189834d2a2228bc89695ef26ef1f8c9c2512d8b4a16acb5847c78eba216c418862129c214bc2d88f09225a0c4c1a6828b0f8e3c0a896c5b10dca1884a70852f0d6644b41b89377069609d410795732b222a6c439956303a6584c17e94fd15214dde31094e10a5e1cb434a95731536558cb04512d8b6244b44f1885510a6084c4038f970de21a0c85ec34f06593aee1fa937690631884a70852f106242f475d8515275a2cd275dc3130c4253842978f030b4a16ac75d9347167e55b61b294ca9d7714bc31094e11d760d94500827d04de54a6767968b1d593aee297827d04ea0d6475d50bd953229a428a836506da532c13e82751d8920c635993950c42538435995290a2a299c1b2950f06da532c2fe827d13c609d431488311c2a3b0c1ca90bd1df154a62d886e50c4253842978f03061254a41b8956d06ca09d4ab98a6b268e074c7b382fd07ce4fec2e782051d9d55b631094e10a5e1cb4a65869505fe074cab98a6aaa5314bc2d8827d04ea3b3c41f8ed6a8cf09d4afb4f039e0650a4b45953d1eb14eb61b2836d299609f413a83591d654e5618996b490b71d7431094e10a5e0c7c42d8f092bd62bb452a85b1069a0a2c18987c71e073c0c77d4bcf861e32ac508485b8eba1884a70852f0d66216c5e7872d06ca4e525e7c62129c21a5438e8bcf15a24e565338abb2a522cd25e7d39515da27bc52a85b10c060c4c37c93ad179d4e5618792a710e621dc412876b225a54a4517826f070944b654c95cf13c5216e3ae862129c214bc359885b0e5a0d2c1b2968d255e29348968abc90b714543ae862129c214bc35986950e3a216c568968d2d725a9a42dc31f255e145442d8313258f0d64772485b8a2a295c4ed85b10c06216a957c51524453c0e781883fa9560fcc41f51e390ba21aa568c36f2389217636993948af32b442bc885d1e122dba508c701051a1b4c7ee92a690bb2b443ae86b31e12478c361861d2ada217453b834d05160c4ca888a0f14221be443687c1056a06942c5949d1ece55cc5b64a118b4a16ac9a38b6c90bb1accab686e50c3a1b0c382836705264b1ca0284810a2655cc5b6885d2bba) (ReplayFast.packedGroup 6 0xc7c65582890d660c3cbcc86d32f2621b415b8b1912ba25849918b732aee577c2b08ca5195e2e04bed8b7a856f5e4c187852f258e0d6443687c110d60a243598c9d056e125c42e57db89c25b743ad4cabaf3229c454088f311ee4c8c31093630a5e2a843ad84850a2a32ac1ca97d987f65f5e239843490bb326442e5323af5614b49915757aeae220a8c0c54323015f562398635212d42c610b90b0ac5758ac32457d3aaae44349144fb18c2e5cc42db8fb0a0470d4481157d18d5e591eb23912aaf9f0fdc41c57cda0524fcc2cf50239f2e1d9481185d50e255f2e8ee9146ae7b15a4b9e570386ca5c0ab03c7092c0d42d638390b49fd31c1c7f453318bea4cc28eac61723a94b8e35e92e2979f186c5e750e38d7a438aaa6c29d2a994b9630792e4aa7f1d44a9f57ab8a5a0d940a283470d2a5eac440537b8d624dea153c6b5054d5f262d285a90b3a2faabe3c0670b9d5f161fb851708414dc630785a925ca4dc48eb57c38d361422be0c6e72e955efe3469406a91b1b84a4657bd88e61162bddc46508755ee6186831f1dfd5ede29e81031ba5573e12495ceaf6b16ac2d48aa4acf71fec403967aa7ef4fdc91457b38c3a4692bd8c52d29915ebe2949720adef1b1429683672ded48de91b910aaf5b16a48e0937122154fde2d493f6af5717ac39657a98a422e129e6c6250b564f32bd3d7a310395e963128648a7ef4774885480d901a442a7ffc7050dc61aac26f8fff02464fdabd1c61d0d861acc3fd88072cf15e862d291bca79b4f348855679acf2442abcfcf9704260cb2964d2c92f3b1f84956579b86a247ac38a56cbad965e4ab52c30f2d4a5e4abb6c6e72ed95e66187912b069e4d3a1d5c38907555e067cb90552f015e5e3698b9f061e5e5635986f4af271acc9535791ab6e3f4abc7c63508b95e36232866e8d0b1a14866578b88d2181c3265789a5ce2f428eac63123a95e1e29f921ea00f21b443587651eea401a83bc63520ed5e16a0097839122201c9e15781a5ba13e2bbfcba521762882394c6c50e51547e35a951ea7871ac49e1577d900e1a2ab33c6312ccd5dee0818bb4aef31ac43068576aa63206c7ce9530aeef434c44b87d91042121c2a087310bb213e2bbac63704c15dce2fe8260aee314dc86655c19522570454d576f8d0a13dabb6c3cf09bd5dae2f585f10cd95da606b9596aecf18c42d047778ac20e743bb57658126100421d57638f6608ba258c3b309615836b0685b12c262da2b3dc6b32cf55d8630b95a18d8e5682bafd50123f940e62d581c120715d7607482ccab5b153420295ad27595d66bac832caeb71c1c20285491f4642d412b82151f820f24a015759a1921c62b98c6312e615d5e3e182b4ab2b56542d157558d6638c2939c6d3061a49caba9c6050e2148ae310922aaea30f241c945998d1a1662b33c6170b6e599aba7c68d1099599eb3385a0ae9b048ca55574b8c321b0ca815749a6c2044a964cf970eca4b2419657318c2e5cc2ba3c4890a925d0c7d1562f8a9658ba9ddc20f06ae5c7c864832c9cff16c49dd8e7e9f6b0d947da574586c640142f6901ea3831acc8e057438dce0f3c9e39741a8a2137a89ac6cd21253eee7dd9134a52b1bfc3988891252a223ab9fc80d23ad5cf62b585c51a15597e374965eacf7120cb3d564f900e1fec35984a52c9e1bc2b66c6212d99328e145820f034e0ccc65182b8ae7718c43749202ae6f120c35987fb100e5cdc25057398ea221c298fc62f04264c7ab9bd64f2c254d161b39344ae6b218c40e84f0a2bf127c8af84f0906b3efc41a57338d8a0d9c39354d9a9b21172b98c5b70cd95cbe31b87070c3643dab96c63f0e915cae7d281531f454f9629593e4ae53185c2c157278d520a7c2048510a00f401c3885725874e0e4aaa7d54b2a9e1422b91c1430816144243cc5a910f15c861ff94c8a4071b442418811100e12b49019612ae3f0d5c3db486986aa21a280cd0192ca95c763ae90daab0b06c4ac09584853f0a7414f571ba99217c4847571988b25c5e05e91deae2b4e5c1d883e90cdd4af630692bcae271b8c35547ad8e661eb2b88c6190ea21c92b1dc3130d9a58eab87cfbf24755c36018802d2b715c2e27595b8ab434694ad0570989125bcab83c05d00be0634b2b56f3880a56c6284815d0a211d2e3a596f30e9d4a26105826b25113ed60a2852d1f6a56c43a187290d261a54b8157058912152c2885703828a14b41a397018bfa143ab7fc62f2bed5bf60a28fa2adf700bc01682d4adf314b47d256f78e5a17aca6450798d8a14b484e4e6da0f239b2b7ac54d28d54f3e37193ceade718cc3ae56f1880a144295ec309073a1acc3f987fb257a069416680e909495bbe91d96ed82623e8ab75c62b10915b86b709566add318bc8fe56e786921a743a755038c62540ab72c6e725394276394909d0e595b8e1b69494a09b413442056e1911e41542a28840adbf50048a4960cadbb16dc97355038b6e540c2c156db826a151496c84f2a74f18341ce83f70c661864a0385331082207c88a87fd274e438ab6cd39707620fa433553a78b4a4e9ab6bc82110815b563a881c8ada7080c92c56cf89c23bfab66c5290e594a56431905525295b2631a84730cdd177e37e85dea05b182481656bb8c5e40ba805d0b72016143ab5ac87d1eea5002b59c6e922315ac60a29176ad4f))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c1b58b4506a2289c356869507060e0413483092c0a48643638b3f051e0dac5a28351144e4d1c2d28f6703a618f4362875713661a4c346888310fa201c7e59613179a2eec268810702125c8caca82152ab206ac13082c91fc602e471d478b8d2a1a34b04428f8d8e2cfc3628757051e2d141b0835d1e1d0a3e3628757167e0a941a88f0f05820b241658ef11d06367418a831727760a3c148878b03515e5e29993e4ae5b0df432544a5804a00a4252570f8792137a513d117144d5bbea7e87432b971a543498361028a0d1c2fe8510a22f2cfc859c52320f92f8630d9606947318acafb4a27967e1b1c2918a2717c228e451f86cf14752f865138b3f0a461b1c35691170d9e2d2cae58be117c61b1c8599509168942ce3628757167e148c1a887b71106221c44488070ed21dac88585a50aba11948598672ad1340943db55cb8d5a2cfc36391ab243f14fc90751ab8a462bf4bc9886d0eca46aa909c523200e5e4a88bc6c717be2f863668b3f0a4628ee29f8f90944f1b1c3468a27147228ec2998abf967e148c5f04a3babba4afc57b96cb157d289e59f85230d8e1b14356868d0d9e2d2c88b921f147618ccae5874b27d2484c50085390a7a0d445178a270f6e3e8c43e81312e1d572e29186ad0a66484cae5830924aa1bd2909c52306da28041a89212ab9714cc29186950d1a0c0407e9209145e4f3c9338a26a43f445c59f85232bba14cc5f0d1cf17c22cfa88bc6ad167e1b3c3639117110621f444388071f7e1da437a921f0a460c3c7628abd276a5fdc57696ef15c5487ebc989f0a22f1ab459f852323552f8635691aa96971b3c30285ab27ad2cfe88b86c70d8a2d2c5f2868d167e5cb4bfc93ad17952cfe36386c5173e445c5a58be50d261a44346875d0c662f8459f874f243e2becb448b432b96155c2ad85130a2a14842328bcb16f2152c7d78fe909c24d740a78e3cab971b1c3628b9f16962f943198b3f0d1a1d3c88b882b2b9604d45e5854b1772120c36887c6ab97572c41456898d8a1b1c5a58be51d8a2f8290fcb9f2d963b145a14b3f86e20dbc59f4be18d8e1b145a58be50eba18cc88b8693147a5a243a18be106da2d0c5ee8131243d2f865cf8afb06e65e5c5f09254aff32e7c28a96bf276a04d44158b43100e0db4bcb8afaad131b1c3628b4b17ca1a343a78a3d04d65a24bd8ce3d1d865e86adf90d6a43f04d4b788bcaa22f1b1c3628b4b17ca2e7c29985390a7a2f2c5dc8fa3026205145a196cb15f6577451e8bdda4760d3c1359116969714fc36386c50d5a2e7c3668b4b147a5aec44888070dea0c24bcb8afb112a1e6c317872f0d261a345ee8f9101fa2f841bc900097c326c44d785150a422f2c84f8b7897bb14fc90f81890a2a14840988bcb244e2de25a5c6c70d8a1b345cf86ad0a7e4fac57d8735112222544038769221616949a38bdd0b562f8431b853f0d9a1cbc7c887570ab61484232909716f11f1e356868d1022201c25787c70de92d1e05c80a6967f2becb658b42966f4adc82a963c965b0d3ca984b21973a16a45d14b13975216c45cf4a6b890e04d427c4a03957e2d2c3668b1314065fe45a4960314d646e47c04b1396262c842908a030aae209c7ba8abf1696280c8bd4abf94065fe45a48b212f622cb424198050ea22d1c3688abf162614842ab97a110552afe59f8b3707fe5fe45a486210a525ec459686d11642120c501960314d63e0443588750fd61da493784ad0ab62afc1d984650dca5d9421d96f5012a18fc22e8371014d601659f8b372f62280c270854d1eb92cfec028b212f622cb42418a030a2a5fe45a484e10da23d6c2978b13108246cc40e97a3167d601659085152f622cb424197f916921d44c028b4710561b44bd0580990824e6c9715807a10a209cbef580596425f7e28a93b4af635fe45a48b2122fe1d440e497f916921014bd84a03aff22d2459097df0a7e2d2c3a88b470a7214f459b8b2d080a5324bd794950a262c4c30384690aba20b44158825100e4bb4bc98a02afbf14f429f97df1659483e29186b90d9a483abffc37329295fe6bff8b2d2ff22c4c5909649166e600e29c90cab00318fc22c57ff96425ff629e97fb86ba5472bfccb21232e21f484297f9166e14e442057f99642465c44387690a4e1014bfb8b2d1f4a15247d1972b02b65fe429f8b4b0aba18fc7d28fa302ba056cb958549080a10342328459293a0d7468a57f9881a1564690846508d210545a38e490c6a527422c57f78a7a155abfac4050a9a1422bf9c3132fdd465630885170d0219dc8ca90ccafe3186c44683fb1e0611cc76357efa27645eabf6c0c50509280e55f83711405524e1f89492afd70c4c35a86f2afd314ec36b9092afcf146491457e5842a42d27cdc5371f35413629b904cafc714dc39b8f79111d5f860ce8302af431acc3fd8807093a4f0c37883952f422cfabefd17f16955f761ff9704a42f485c27a57db8c32186c58b55998cde19cc30c8756848707dc0ce824303a9547e35a87c3100e31b4acc951ead4b0adc54755df8c364b1e3ab866ca447121424e521b8d664864655c883193b201cbc9485da43621b215bc2b706965a9215bc2b70eae0b6418f830f1dd20d6415b8ab305b20c7c187875706ba3ba215bd799056e217453888f311ee4c8c550851b244521761ac96a4892f0d6477442b785b2) (q (ReplayFast.packedGroup 6 0x7acaab5149a10a483287ecb052f322d3284bd1492381412636695669de30f2422c4ec78a26290e0a2970123a1211631892008483189c824413f8d9a04fc39a888f0eca445a09fc2410d8a3e4c12986cd108a5e145d4813f0e5e1d5c4bb89750a260d84920910710f35f54781914d01820a02422c241027e1b14422950915b9211635693ea84831b341208f90879b1b34bc19134848304fc12986c50a26148429183610482441c29185150d9a1cbc3ab87352f0a224444a88070ed2442c2ad85a50b5211945e88bd50c62425a120c6950d2648f40a2895912ae3dac1a3413f827e212c44888072f2604fcbcc884b111e1d943629117164904fe8bd888f0eca094c120914724521464289926b079a224440388930d9a5e14422813f0b520d44501413f84a645ec4498891100e0f34120888f0eca49ac8a392290a2614643669785108a16941a886930d1a249c4948ab716162c745918faf0c6244640a1813f0b3a07441e5801e908b0d2c129860b222a1b3435686930de6555c2ba8309034a0e54166835116162c74591861b07fe3ebc0aa843c84830f348bd888f1f2e224440388110d8a2c945218845174a18ec10986cd0d8a1a3443c85a50b3e16740dd83b304824b9c5c684b3095a05fc77848798d9a1ab43784845a2f6224c4488807079a1b14521823515ba211439782530d2a1a3443c91d703760c2487e4a438d8a1b3412986ad14863fec5d24a438d8a288456e86cd0d5a47a49a343cda2f6223c3b290551122201c366872f04a61b14346982322164f0c2d285a92bc63b1c52183cd0a2a4b6a521d15d148618dc24a515d8c6218f452343cd84a6201c366910b0b52169435686f527861b14349868d22ba5914901859f0b3a3e4428985212bbe1e7448c8ae915e62b4c4fb83cd2e5e571ca0155dfa68e074445f8a2b142a28d41e69828a2bb0c24366872f0d8a1a54348868d148612545808bd11f2214845bf8fe922ba577a763c25322f6224440386cd221616a49e1872f1d8e18ec31a84949d8f08d4129917b1122201c366910b0b524f0c447876530461cbc36386c5305612547c885130a2a1484c168bd116fe0ffc30d980f08e63c0c4468ec6b05b144c28a8fa517a160ae34686c522f62244129888f0eca608c36688072216169411a86932c8a480c2cf859d30564b9c574582b83a2072c97394591f22262c28985150a422ed45b39829a8063ebaaf1ca03169a18c490195e2b04f14ec39a58258a7e1a5ac02d8050ae9608e3059364b0431d5c8a6581f84aa1172c0ec20b06415e36bb683cf20664aac084906ca5ff14747be882125fd1a5e39b87350bb61a5a905c3f50bd6182c1ce920b083a1694bc6581b828a1442951c4f30d124a8ac0cc68d2dde4eb2c0bcfa3302b04c45ee581387920e4c6df962eb0235fdc4028828ab9b150c09a84852b99576e29c96beab9b145427995cd10454d560349354a63b11cc1fd86350c361a543498bcf086a05b40ad95db08ba154426883c92639603e23983fb0c6a455c22c95db27fa2f3ac06c5492b95602e2909232b00b0e545e744a3890a0e7428d84a2aff31a4434790f8accb18ec20286c70d261a342a49747079e40cc9e3908125560fbc680487f90fe5fdab04c87f23094f4629597f4a03340649b2520b8a4e438c8868718a36f169cbd251278a3a599288bc6ad243139b629f92d4967f0c3c51cce6d2431094e36382531472287459f86ad21670d7490c826b20f542ae2a696f09de31a2419a4b9b86a2449c864946494732cfc30982530d8e445c51c8ba12bba0dc43468b3f0d5a1a545cd82c121562c7c5c483510da251948ee95609737094c363911714722e843468b3f17360dc428c96f517212e6e12986c714722e8488b868d167e0dc4aee8b9b0d9e14cc35686950e22220c43e8811100e42148db830101fa3bc45c4909b0a9a2e42778c533167e1b1c35686950a962e4477890b2a36f094c3638b9b0d9e1ab491a4a39a22e1b1c59f82530d5a28e458f83510c265194834887d17363dd47b39569079e2e228d5c6371fd128e636691170d8e2cfc12986ad058228e45cd51178d8e094c56c911717225e64b418b1ea22f1b1c1298b3f0d5a445c5d08545243a212a88bc6c704a62cfc3568ec52c8e2c7a859c4f309ea1a2424385e10ba62e24388887d28c63efc19a8b1e9de304c409a8fc7163d094e59f921f04a534062d1859d1a02072c2e742c186d6532c160878a9d070f9c10085ce957f1ab434691b72406174c4418710851f0d4438a4253851e2cfc36386ad0a462afc74182530a6615345138b349d5b18149b24a2786a2482a129c28f144e3a0c55f8b3f0a461b1c75695dd1de2094c8598a2e84a7466436291710eba577434686392c8a2cfc34986910d1e5fd420285111ee2138488b948d0b3e0f2c0e891ab0cba094c2ff51ab880a117c8ef805d2805445e202866308be477c05c815d06a238d27b8d2e70cc640ca778cb3f0d8e41f45004ead9d062afc1478a27167e1b1c3498ead157a2cd4ba3840509c22cac288853d020641d46e94ead8c721a4c34696cb15da5d1c2028ae30a2214f409892030faa220c7b84e83b0062cfa55fcabf0a6614e4147868d257e572c3639117145d36762a595ca859318ec9e8428f8d8e0a3c35691ab167d0a3e59f86ad1d5a1b1c59f828f214a28fa147c6c7167e) (ReplayFast.packedGroup 6 0x13da236cbd30a723df21dfc3cf25ce168c0fd85cf08e20fcc7a88f4908da0efa575c6c50ea6592457551b1a4be3992575c4e123610b0609f8bbf15d628b409a82c1166547be13293d89323592c37c491f827e1b1c362868d0076270c4c8891f079e4b9c31d9081255634043a991eea63b099435693d4a5bb201c37852dba45e094a95ec25304ca1ab44418807157e04fc0508b8123eb1b3c378424784ca094c8fa8abf04a647d4123813f01422e04917c6cf0a464fda8fac6c5027e1ab41298265048e471e5c28d9da1c64454439852122161a048d4424788e6091c8e383952ff217f46ce51c784ca094c35691f50c16471a8fac473048e5fe42fe85f30c36099409f82530d8e1b1435686950d261a3441d883d222a202c439910b0df21a043678309093a12845f5851301d23ebc21d843527fa0564b0c85a29d8f1a2424e424784ca04fc12986c50d5a091c5ec860b1d8e471e2ba87f311064d92763c13f0d8a091c5ec97f904ca094c35691c7072a17f430d84732301091e8fa97f90bfa17cc36282470eae11cc30d86c70d221a3c763867127fa5362123c4730bfa17cc30d86c70d8a46049fe845d048e60828c0d181086947d629c826504a61ab48e3813f0d8a276430d97f90bfa11cc917848504ca094c36386ad0a2a601c27892c10ba604d45a8821d042e086cc0793b92639471e30593650a46221444191150ff6201caab910b0df2069434083092eba127a8c0c17108713b1e30d847307f62f3c0b884349b3b186c8e34abfa5b6438a132c2530b6204fc7638265157e2e0c2d48be9175616948fc8d9c9d8f094c55f86ad027e099476392bd014247d42d292e723022e3a95ec5a917022e9c8fac4850a36465cb3a88829d8f2afc12982650c1616a409f86ad0d263b1c5c08bd3174e0e74293936523f2220c5df87fb100e535495e84050a9256c2763c6c50eae3b1a259c10309653b1e363868d0c6216942ce93fd2232094cb4c84e11e8615cc7fc8e86957f169455f97d50d8a1d5a5cdc61b0d221a3c87c8bcf033a01f410f4abf84a616c409f85a917d218ec2d292e717862eac1328b9b17ae14742a18abe995732acc114d9da5ce2f0a5cdc253027e16a45cd8ba704ca182c349852326ca221c3b497970aad2e6e3499227026204fc12985b10d1a16946ce859d0c6218f452482650c161a4c91e8b9b169d367613282530b6204fc3498d9d1d8e2eaa893c6d11f853b1e91e922724962d3a6cec6c727fa0ffc30d8473238d12c68fa922884cb094c2d485b1027e1b1c362868d17da2eb45f5826527fa12c428985210a2a02845ec861b07fe5f5a258c6c50eae12c2521cb512d962c22258c13f0d8a2eb412985b117da16a45f586310b4a1a3497397d5178a2e14368853d240d09962d485b117da2fac31897c8814304fc12986c50d1a290c4a48b5f170a02841328949027e02845b48b5f14862c64b658ad504a61b145c2860b268e16941a8961323ba5192132cb192d962b54305835106f212c4a3240a1827e25246ce8b7316be290c58c96cb15aa094c3628b850c1625744b0835128ca22144419115100e09940508a172dda2e6a050c2530d5a1a5434693470b4a555c0d295590142581418486f881434d1c2df8f6707ce074c3188107021201c4aca827901420864130426584a604fc3628949170a182c5218b1906a25194442882516be5b2c56a8b830b6209948408a169b3b252409f8a4316321b145c28b5f04a6535c09a887d210a5952258cb6909061b444428883222a2044403960d2c26566c5c185a5061218c42ce84b1200125266ce8a4304a61b1434989491616449c763910716aa48a409a887d210a3efc27990c50d124b72763c54d12921a4c76391278a6614f49e38b5292933674129860b0d1a18e4b228a430d26148cc118883110e201c3b4972f0a6614e429e97930aba1194893894916c25e3456551278a6614f489395dd278e10145868a0d0a2204c45cd572f9b3a5c0629182532bbf473cc115127a24e5b2cba38ac8a24f5d1c5864d9d94861b143498b5d162e3c245b88d9d0a9a3b1e9e397f5080a138428881531cb13676299853d278e2d9a521c6c51b3a04fc5c28a431d8e2d745b886ad1ee645c429995df2d7d3dce1b68f7315a53b1e09f86c51b3a2e1431c8b5d0d5a3b1c84792f923322d9c569853324de1fac43592a69d8f1b146ce813f2dde2e12521c6930a26290c36291069b3b1b146ce91070d263b1a6cec13f1b3a449c95d82c120fa285a893cd9d027e449cb8054678b6218a4a3351278262367409f8b5f04a6449cb2ac13f16be14e4b2a5701828a2dca6cecd9d2bc6094ab5bc6930d1a153c16455e3a452571eb5b88869b3b571c35695e306de0db46ce972f2e015d362d283b329195cbe31c82530d1a48a4b96c8830a7a480ab80ca0d167e2b226cec2532b8e578c1b68d9d159632ac91455e384a645c429991cf2451571e35695c716aa578ca7e55c784a61ab4ae395e386de0db45058b3f158d571e8b88533245221f484295c72bbf04c495b55c789e6121ca4a8b52aacf4f1c55c5097a12e419a9e3d2e7278e5d34bb654d78a3a48a28fec35123f947e61ce919723f2535a9dbc5a9276d50aea15950ca5b744348cb44b181fa12c209fc53f027d48362a28547170d480631a8458a3d32094b96515d846602c411645b58b6a))) (q (ReplayFast.packedGroup 6 0x605c5b845b58d8a023c3ae87430e8209941b8819104a61b1c3568693081a0e746ce85a50b52164cbc48bb48b275fd420285112e46054c2c984790cba19a48ef971508c6391472493fb1ab5164e20293f908b2029c9fe947f1c89099629c8264872f0e5c83042658322023c12986c70d8a0994865836d25c2164c3a9854f0b691d4e7848b308b6b11c41b8980e8b273c2458b4397b01e1d72132c1912196064404786c5292a5afc0988135256e2cc20c8c39704a609940c843bf826a4a8a0c9c7431ba90646047819303220e5c1df82530d5a0d448a388831112201c3b5838106120c3c56b8371292a1e2c5c390951725064e1cb81910d5a064c1dfc39704a6023c349854d080a144409883be8323023c1cb819104a61a4c3468b1d2fea5bd4289922911121dac2c9907d13f5164e1cb8191011e0dc409f8ab688e31d748bf446d811e1a4c9e843bf86ae217c8649146872f1b140c88b25011e0e5c1df8a212bba5e6456e43bf8d8a0e5c0c88b250d260efc20298150a2110862029812877f1b141cb82350d8e023c34690610eba603c5cb8531220e14e49304397811e153c3628397172e14cc0c88b25011e094c2b086ad09c22e349848a1115ba04d41df837117ba28821dfc08f0c7e1b14368868d0f8e1d246fa8e3d103a1d740a9814f23363c0c5ae43978a9a023a123c33f27d9064604798190d8e1b140c8824717522c4c3ae808f1d8a1b14510862904a6180c356938515ba1b4c137830f275d091e12382cb84a6099628c95e2848f064404782530d8a3b1450d8b95172e556c3ae938515ad06460478ec50d8a1ab40c88b97032742cc50d4191832214643628191220e144c0478ec50d8e2884135819309c2603c43c87432f61064604783610d8a064412381931719091e29c86d12612155c41588291022415493484f315ba04c48214193811e1b140c996e315b9064e0478ec50d8a094c16c830f2d6e2e94b9f977e83230644047853904a648a443e908506c23b140c99043026213cc243907d0a9e28620c9c08f0a723b140c9907d13d5064e0478253245222243b588870ed2220c40386ad061e54342d28633070a156413484650ce619bc3a185ed25710646047863304a648a4444876b1d8a4fa483e89eb027f0c3c1ae838081e738fc73087431cbd023e09f82470d8a2eb40798b2706ae1ab41328193011e2d7c1658b990a560642165c253027e1b141238bad217e451a0c8c247027e094c3628bad01e62c9c1ab914710fa3efc0478b5f0d2659047d740f38d5a04fc13282470d8a2eb40798bab011e2d7c12983610322288c305921906ba57ec442808d222a60120c9c20f04162c9c51183610323532c56f813b90ba5432079c13f0d8a091c5d686ad0276083c1058b2714460d84079413b8d5a1b14129813f04ca091c13a813b011e2d7c5d6835d0c16451c44291150f6620942ba957f0ca20e540468465146504ee09f8247011e2d7c30d8bab04ea04fc3628247175a023c5af861b1756094c09d8b2706ae451c43e9085110a2094107860b04ca1ab432586510bb2119411885130a5643145cc413b827e1b141238bad011e2d7c30d8bab04a61ab4349923d06c22e640798a230a32519a079d4cb15be0c3cb0f408f881a094c09f86c5048e2eb430582650d5a1a4c8d088851106445440397790aea069404784152bfe2e3c0798191173103ce7d280f3027506468d08883100e14e48ca86f0827714c42a48fa3278e055c5d382cd0612475a047c26504a61ab409f86c5048e2eb48d08885222a5de40d287fd0a4a182c349808f2f8a10845cc83f5027603cc0c885491f46572c0ab815b164e0b349e383511a7a34dc7ea8d3e83232e3c29e84b081e71d5c079413b8a1214cc25840f382e205a4691408f84a604fc3628247175a182c13286ad2342221488a8575072e5de443e8fbf0a4a0efc206897d12f20a9423684710a6213b409d822b03220b2c0ae8757011e37bc0798d9083233adc76086631d7d04ee36283bf027e091c5d6852504ca11b423887570d8e164ca7c8253027e1b141238bad04ca1ab48d08885222a5de41158f2702d23992079c0d101e61e0c3ca875f0276064c0c883510659164e129813f0d8a091c5d682650d5a468444291152ef2164c0b48e548b2708ac78c447188e2164c7b186671ea9164e33286691ea511c67658ed90cc63b5a236c26504a61ab409f86c5048e2eb48d08885222a089cbbc43bf84a604fc3628247175a182c13286ad175646842928469110a44543fe88252ef21944113962a858318b42c94247827e0b0436283bf17b2091c13282530d5a1d4c6ce8b8508da584c8858bc50d9e1b4c5f58b09027e1b1436386930d1a0fec31d83cf25ce420495585a31a0201a423883f308ba136c8ef82f51bf64adc09a8b5088db14e428a9254877f094c3628247027e0b045f6860304ca1ab434983bf0ea6489c2959649178a138436896131eb639fc439849b222a368c2bb82cb02aa3c841158d48877f094c362813f0582099435691c68583445c1238265027e220c44388070ed2584c96d82c117862fa429185570a7259945eb42c1a63a1b4c34092db257a094c30582650d5a221488a85750736555c0138883100e584c43e90850ff6091c09f86c70d8a1a348f785d90c4618a429189910ea61be448f85b515d611b41df8bb70582) (q (ReplayFast.packedGroup 6 0x3fe42d18e830b3d0646234860725d904ce75c87231d9d02863918f10811f0a94356825304ca064404785150a6a120c36893b510565afc93387fb1022201c09980ff093a127c97d86f107320e6c07785a92881023e19d808f0d2611b4bfa85130322099424182530d5a0e5c050839d30221272347c82b2fed028613286d104a61ab405085a90de221d429e91ca872f182c43f87108677023c19d86390322099425386c70d8a1a44347868d072e138429e92030fc620ac2ab855b0a26441c23283fb0ea61d7430d90f91e0610d404a93fd23e2607c2d147538c72129c72e934915e64be44378b3b146a13f61a790a2872f1a34047833b0322099412986392e5a608a19dc19104ca094c362839717a20cec43f9822872f099425384e10322120c368808f04a61b1c36286ad0b5248bcbd6910b16e221cc43588750c7e14f488a87eb0ed24a2c57983970aae3d747af886f0a265fc42e2439787f61d742ab861b08e6144c21a839510750cc66cc849b1e210b2e0818db281431b140508b7e84cb064412983971956094c0c883973046221c3b4852304ca4ed41984265811e0994165825303220e5c34687530d8a08d4ae587968663094c0c88397245e0cc4165823504ca13f4047479786e61d2c3a9c53310bd13f6b5b8aee872f0e5c1948331059608d413297ff011d12961fd97bc872f099425286c5011e0cc4561854f072e572c57943978d8a023c0c88265066212943468ac30a9e5254165823504a61b1c35685150a724b841cb8f72894b094c0c882cb0ea613f425247958c660dcc9e747538da616a440690ba89fb064419882cb046a099404782530d8e1b14346854f2d6e0e5cc068b7f2d1e2f42252c331059608d4132808f0d8a5adc5a443318662094c4a483310322099425284fd20fa0b2a27ec9051212149c28e8ac9213e2b82252c25306620644346808f04ca0b2c252982310fa3efc44188070ff632ac55c8213245e2b942918633046a1ab41a8832d0d121a0c24e910b072a0e742d284fd1736446227ecac92d962c32252c4a504a6064419882cb0c5216c4356826f0a4640fa252c33104ca06441298cab15cd0cc6362819104ca2ba41659793061e21dc3b5826b07090b2e1328191011e094c362868d059612941988753195627b2252c08f05961a3425290910a6618cc132819104a6417c27e908f0f2a32ac047868d212214cc82f8633211e247c3cac19104a61b1442f8af31e122b0a27ec08f05961a3482f84a5212214cc13281910d8a1ab43a984fd1572164e2918a2689fb1a34362808f0322099416587531956094a252c2cb0b2609940c8808f0d1a0cc45148ae720be5b2c5974331a2fe023a165c2530f2e182c2c9826503221ab4c118523110a220c4438889222a1fec3b4876b0f2a129416583312d96241c1a8855d07020e0c18a8317016a1f1a198c2cb04a61e5c0c898231106201c132808f0d5a1a3419892a715c227b455c9209257d0cc616584e104a61e5c0c898231106201c2918265011e1ab434a868d254e27b455c8fc706de4afc27e8f2a8597094c3cb81913046220c4038265011e1b1434682cb0a9625e432092bf0eba5e4c047854b04a6064491782650d260cc4ab38a028663023c1298191304621f47df88830ff6148c91786ad0d220d44198897d073a127434496ed2f3525f60508ace86635f747f48131066125e61298191245e25e4ba389f292f3094c4a4ccab03210b2e3cb859304ca06444a48979059627bcb6589fe92f30644c01808f0c821ab40c8852304a6608c44187fb094a182c44291150f2a22243b588870ed2201c3fe922f2f262bc455d890f15de289c1a885330aba0e041c18315062e09a405a8f71241643ca4a4c08f1d8a094c0c89823110e1da4291922f0aae14cc349868d0a720b24518479784ca064436286ad0f2e27dcb658a07254e21d43b489492fbe28d24a4d6ef011d1e5e13281910d8a1d743cb85b5123e2b0c7848af3011e152c362819104a61a4c9e38fa3160204c436785a9246e48ea48fc08f0322190412986c50d5a1a4c348868d0da65b2c95388750ed2247c3a78949276a157459d84652e8e4fe450182572f5a3fa458b49498a42145458b93e51675247e299854b0aae145459d45b58b6a2ba23cbcec5011d164e2c9864504ca064404786c50d1a1d748bf875394562ba482f85b5ad962cc22c9c6c50c8a06443ae8253011e608c76d8523110e14cc8e54265811e1b1434682650b2616d43cb8753011e1a34319874f0a665c040c8479784ca164c2da8191011e094c3628797245e5c7448f47978f2e023a48fc08f0d1a5bd45d8485f8a46577a3cbc6c50d1a1d4eb7a8bb48b6b52540474593811e0dc41b682650322094c36386c50d261a342da8523304648bc43e88870f2e1da42ab855d0a6611943a9863f20c20e5cbfa840527f21d74288809923be164cad8813102a6061ca3f839d01fa38d405084d926211f1e87996730d124eea3cac39b0b6615d23a9c1910a46094cc1188870ed2155c29982530322608c44187fb245e148c305808f0d8e1b14356868d072e14c43a98a0314622db41a88213073a3b1cbac47538322148c04782530d8e25241ce8abf0b4a4b9ca4684e127fa3cf22dac08f04ca1b1434685b522fe4eb45da45b584ca023c1b8836d0d8e1b1434687430b6a0e5c58b8a1516ce) (ReplayFast.packedGroup 6 0x4b1e3ab8670948b183c5258a4506ba4b1a8a1c6990d4e0dac8a891772252467c2fb856925a24ae40a294df2a52503447989d71366268c4ae81a722854b1ea3291dd23ad4af605c8fd2a2534b1c99492bd188a5114669919f0d4e15a43488c9105a64e14046815922514ee636794e2a2530d2c1b4917727724f445f2912914954f467d086bb110a57ec88a92e5147d4ee65548ab313ce1adcafd5385a57a4b1c99487978f2e310a648cc45005a05bc0b591e918aa316c2fa85e70f2e32545fb86630876324420b8b852cc62d7a3cbc797187d4ca69638cd3233e31643328c5aa63b0fcc4f9531182c20b4a934c56924d22aca963d2c710ca4c3e08f90d6a6130d741a78b50a5db0d241b452c78eae467c34c85ef0d4e179c33880c7258e0c0c96dc11f03194b1e2f785690bce15ac338866d07e207ec2e5526996a2571493452bda33e17bc2b485e70ade433c48392c6a56b15ac2b684c507a14aae291852516bd334e66990eb10ca1d5c955811f18b54aae86b8c5aa1d743ac8cf50f1844e2ffa875c5a519d3179c2f792c699a716942f3919f0bde4b1c3ab8cd3233e16942f385ef0cd6433c639857319c20fa4a0d4cd3a33e16942f385ef0eae19ac2b4856b17be43ac6748591190e0b9c66950eb8ad226dc4d980c904061a64353869f0ad61a441f190f121d6507c8b652a38b522e9a899d133228d4a2ea6f834690cb1a64353856b0ade0c044329328a50f508461f526986a6319a930cc71044e301a92ad1e91799108e2fa85e7084547a62b7856d23d1493636793aea33f1d6c8cf523d8e46324a91bc5e70d2205940b3872ca33f15a42b585c5186f467c61b520b82ce10d264bcc73192e089c6044c2798e632c41578c26a4131cb41b283788b9315a42b5806900ce17228f7c62527b547a6a0190b6a38f054c1a3519f9a1616c48cac5690ad6562288bc647192d4436353869105a615a42b58d0b18e632c461382af214543be34c86a7049a092c17f4c45989231141be8c42a19f15a42b79516a17f3164a218c42986f42fc5588c37169e15a45f1856b17d2179c2d490ef0eb6407a85fcc37169e42fc3ac82a50ad22f8c2b781b706b2069c1b28c66a17f15a42b590be986f15a42b58c37217f171485f4c37a19e1d64152834f0ad22f8c2fa86a50ade06dc0d38c670e4630fc0a8850f221a30da867cab1219e445c85f83670eb142fe2b48be30ad642fc5f451178ad215ac2e2511198de15cc66d510d826a2f5a877c7552e79433e1a7856917c615ac5f485a90b8a3322864c0dd288d42fe2d48d0aa17718ec1e794fea14f0fc44f950a3955216a4556509f8bda17cc3365095811e5bec95a5017818a36c27fdc3ef21dd3fa630994649fab1794a794fc7934e25a435995729f6709ac13a88ba9ee71b3429b85150d6645249f04f71853e3eca7b1c52112513d4e371848914912c062028b009e9318fc1fd84629e5706348a74ed98c6a010c01e83fb214d3b5e29189289d8f1b3c7fd4eb78c721b84b224e8380ae016c2734e498c6a17ac221866a9c8b0f94a1d46ed9a6e1abc30286270d9a500437691e9112534de30296b528c902860508f429683184cc0e471b805e521226cc20b219d061e0c384d90e3614fc5a08bec97071b3cbd64b4193aa27449914a49807e010c26f471b830e136429f81450a6627444ea93ed175654148e88b830a4e1c6c3ce917720fa292238dc2b7175513660c3853f169d0f16375829d0d55061e72285331c9214f45978d37078a12247d1863f1d06280c8bf86e30e361e741b986dd1d8e061cb248b1509d601ac591949d0eba1734bd691bd1681061e2448fa31f4a136407e80dd0216047c2958131162a11fc9fc8c530132095c0c390b50f321c7c3b28eb69d8f3e8c371848900ca13ac8884eb7969a465c591471b9a6e12247d1863f22fe3e9437195dd1d6e4fe48ef80b90e353ade69b83c51f4a49347d28fa31a6e12248bf86e3018e1c6e38d947f09b11c6eaee8a050e0e037499e82f11d6e1c6c62986aa9d6f144c83e8b4c9a6f101431f8fa31a6e116423195dd2e2d3a0eba1976d079e0bd4a7f4e499c8a14cc29e836f1f6a05142028fa30a1a28a45e0851320f93916722853328d6101434d981a9c8b52546f7c53d165d36461288faa88371cd47ce90c68823106c20888389ab703549434d3d808652da3bbc6bd0a421dda69bc6e309125d04b174d0189125d0a5d8c12124f52e961ac8ede8fa351a43e89536847f0d647734239847e176c11c4b9b86ae083c317897c96931b5cbbb48498c56083c30a88489627147c8cf4b018c7e118a578c3e307a12bae33e871285c3040c170440b811e1c1c2fa840b2cb92b9e04787070912152c37196612e092b3e34d85030e8d28ce0e894fe93ef1014287472986ce1ca2211c0930879107e21185d3083d27ce2b585690b9526468cb910d25c525f680b897d0cfa4c3a4bed02f0cee405a4bcc6050e25252630c9732923f208444a882321a61a5a484c2070645241e10081b290bf07e4400480d811e0b5416881ff24b11f1e047909c8f2f089c5f94339ab5a18fc2a683390e991d4e03d801e8e231c1cb0b46c5841e42f22cfc6450eb512e634486810cf60d4424ed5012ebe541c389425d88aa0972236c66525310e5e047802f005a0b4a19dc08f00c200bc016805f2ae1099625c84e084a7)))) (q (q (ReplayFast.packedGroup 6 0x8d42088c7d1fba0dec6258c8d0cc208dc6074fdd882208d42fb86a706f60d2263ec56b0ade104411a81dd17c530b661682db18f932568678c94989f280c0e08a089487290c5d6406f80da01bc18e4c419882313a522ca4508224644a0d4c419882164462c4be386f631fa522ca4517c61d5a60bc56b0ade4fd25f1cbe30822179c3919345063d29165228cfc97c72f8c67e84110d4e15a42b78691063e4bcc7ee875708220c7cb018c170bce1a443968127058605b4ad4933122852f8e0978411221929160978be3148a10442f785e72b5219b2886c32500de13aa7eecfdd148a019c7e98c589fbb2914208925918b133aebcc8ade998724844e281c111892f8e2b7856922fa1d6c5f14c6ba50e31625f1ca450ad2342c6708c730ae646545f14c5184c20dea601cbe3034e2ac25c0c5f70d4e4a2a522c56b0822081c2b493170b9520d697288352705104652285e70d221044393855fa2521c92208cb8108223f742af8bf987e652ac03589f28abf15b42088b811fba15a48cf8663294629142b789070bee1a9c2af87230a5e2fe40b1815718920d1c6618c5118d605b46014c6b869e2c9a628c34f1631300e1ce8c6b044a323a5fcc6a70ad21a4416a8867284630645548a8f1b3a2a022afca450ad215b4a5184110bea179c348872d268a10d41b2942317f2054491b90b719e633ac4338c0319b2105c2af8b5e97f331545fc8c509fbb17bc2f3919f0cde33e41f784eb025a31625c0c411148a467c8678b810cca19a4638910d0ad23f74554831319f25a2c6564fdd834e3f72886cc710d4e179c348934506ce332416a822b02da301a7eec6b10bea179c3488a8f1b3a2a0467c922b2a2a46025c0c411148a179c34887250a5e2e0265fc3f308612e0652285e70d221c942968b8098af1af46ce4b818ada15a41d785e7148a1a44393856b2e660d944338ce10abe2e845d38c57151d157e2b5855f073a2e045408c578d9e4dd22afc55f0ad215ac5ef8bcd168a2aa436786ff090a0a2c7ee910a97f31a64353855318a6315c1f989f300d607ec27484c10605139610390a6886308144f94411948a10c4867919f0ad2179c2b58691082248dc272866917f21cb49a2815902d6428ca05802b0d4a1a9c2b7856d215a50a4090805701ce007ca0d8093182e3144626841318a92fe691b90cf0d4e15a42b5869102e205b416a90a306b23122272c5e70d221c9c0b887248823291421890cf0822467c2f3869109ca19a439387252e6605740b78bf9215a048402b805f24d236c25fcc5a52219139652285690ada2fe427283ae982f15a42b58c1689cb17d42f384e497f317d42b485e70ad610e45fc8c17acee2dea5fcca45233e16942f385ef0cd610c486784110ad231ac5fc827b2ada305c3918cbf198615cc1158bfe99870d3c5a24c178ad2305c4d989b723d22f3428b8c0519da105466d4c17a4c244425fcd19f0b4a179c2f7866b148a10c486786990d4e1a44101827703ee21945fc82ff24121a9c2b4856b0d221c8c16790a32022305a218ca45233e16942f385ef0cda330c218923d0e464cc62b585690ada14bcb3b92a3075e0e74647925597fe08a465c523d998616a42b58a450bce15a4348872d06ca0d9c501953b214510c62f38a450d2217bc2d2919f0cde330c218872d0ad615a42b7816506ce428c0db81a7187d10c62b4856b0ada10c4b3b816725460ebc1ce8c4c998729148cf85a50bce17bc33685f70d4e15a43489255247a4cc4391815b068e2d140b3816d069e311416a968b19854cc692a923d148a179c348872d02ca31542b489b7136647a45e68515174149562b48a45082215bc0d981b700d607fc0c68367188948f6522919f0b4a179c2f7866d0cde17d491e92550a5e10f292ac5ef0bce16948cf866f148a19b491e847b283548f62b4856d16f650548a1d14318c22fd463482290832319c3918c6ea28715a44db89b322862fdc1128bfd0e46301428b9254a287089c1158c8f1916106491e4411a33e17bc2b485e70ad615bc03480670366172c8a184110cde030c0638796a65306cc943441180d215ac2b480670b9615bc52281b3233e17bc2fa85e701820324335841128364fc4b3b926122221c8c635857317fe4b1e1158cb898d731ac5fa841518d149865f78573082631aa5f7cbff082e335a208d19f00d215ac2b480670b96179c2f780c90cd609e482c80c1018a09a42b78a450366157c5ef8a3f041618b45f78c3f17e6310411585911892313c1c1872326621f9462a841116f5450e034856b0ad2019c2e59143018a31628a1c0690ad615a403385cb233e17bc2f3866f22863252621cc43044a31228a1c5690ade019c06181b324c144a60b48c5a99a71d948a34a458eae29146698d0a948b2914894919f0ad215ac2b794232286545c98c86a70d223f5c62d5143840e429c2f785e7258d291689485690ade29148a1831903664ca265fcbfd1972105465f5329a252334c99487570ad61a449c293591a154e162b4856b07d651dc68553298eae33f2934c6990d4a1a9c34f869122d6092c1268306a28744a4669940d28460da4934835d199129168948cd3148a01a42b4856b264e51dc60380670ad215bc0d98c7104560d846644a45a28644a41848cd3233e15a42b58db1265209ac5228a3ea65317bc2b485e70ad6325410385cb07e2) (q (ReplayFast.packedGroup 6 0x42a607c0b5191e303c6264a458abe0ba45224c2d83ee092c82c4a458abe335c52f80791942046c012900f0076335452283e519b12916012855f19ae297c03c8ca10236403c01d8a4494bf0f4c1eb8a45948a33622afcc4d018e06340968cd8882315a42b781b6815b0abc0db8c6880f331340568c8f00f205440a7925485af09348ef40ad882202b203cc07917fe02b416b8c8f0823080c06482850cd2338203ccc3b189a10446478a5f0abe034403c878501de0a94159940d18d1297e056802b022e336461783ef21ea07fc6348165044a32e2208c0ad0056034403c878504061044077811719b230bc1f790f4882315bc2b4951718d20acc2af40ad989a02b464785f50bce0b5c5ff814f246e059c66d8435216e441a16bc5690ade089c8be8c68815b02b45ff8c4d219e104463440ad815a059462640ad8ade15a4a8b8c6914be080c05680790f0a03a42f785f70d4e1a4465c82d5056630b403d8c3b01a203bc08b8c4d185e405c16b8266985b17d42f395bd086a059c6264c1397de2b160ae8cda94bf080c9478cce8f230484ad445c98ad215bc0d94411a58e2ffc03c82e90ef605440b48c3b19b62fbca4b42e999ae02bc0598c1117fe1044626407980f202b660b82e7199d01e66408791185e045c2e480250072297c3b782e900f22ffc0588c8f2da6313203cc02b19021e4461781170b92009401c8a5f0ede03a435286a7185a323c0568c4d182200f403c814f2859297e61783d314be13945628cde94bf15a42b58a5e8f23304c3c88c8e982717bc2fb8269182609840518c4d02420632609cccf05d217dc66c945106e6474418f4a5fa8ee44823c8c1212b520ba63c882e9199d17260f181e7191e172466f479185b2320401c87a50f22009434c86a70d3e15ac3488c2f022e033c08284a7185a323c0f18c37186601a40548a5f22da1dbc6088cd5046e0ed46094c37825e336252fc6990d4e1a7c2b5869100d202a405e916d14be1dba619c18d189930b64218c4c981f270466c4ac587b23354223844919ba06146084a5f99ae0f5c66a4a45a56a33523dcc0cf22e917262b4856b263233822afc165197110462fa85e7241611ba11dc03d0082099a0b5c64b207a25e209dc5e70d2205ac11d8c5b199604ec0b4872482772914208813b02d608ec2af8ccb18b615a457e86a70d222c2461b85a51962451c44291152aae06949889586847705ac208813b123a24842f3869106961c9c11d8b088abf05ac665816b027610442f386910b92157c58445c9882215a409d8afd04d241ec8a3416b882215a409d8afd158a2c240b585a50f720d2c8a38885222a555c0d286b70ad62c0c4908a450d4e1a442e491ef25ca2c1c52f82d302c23242562c16b027610443dc85a50ad62c0c2b48afd0d9e4dd461645c98cca17223dcc16b082204ec490856915fa2914353856f0d22241c1678a5f181e448a0b5c4110ad604ec581856915fa16a4208813b0ad22bf4668816b16122b143dc8c71034e30b61b38a5e8f7315a42b790cf036e0d8c3dc8374958b291465684110276248435386911992303c1be8c95059d05ae208813b0ad22bf430586b7158a0d2c8a38885222a555c2ba81a502d610442b48afd148a1a9c34894131fee297a0b5c395082217d42f3816f02d6340c603843d08322b52562c411027624744908cc904770d445c08ac4827708ec208813b185a433c52286a70d2232c4643958705b60b4c6ad8c32985b15ac2b781f703b1270609690d6847730b43ab413b882208ec6318c4f06ee270409d83612d49318e61690ea98530e5c4794c0b985205fc60547b98bee17bc2b58fd1220504ee6168a450ad215bc152813b17ca06dc3dc413b827630b461b8ce90ea930de2f785e70cda30da09dc5a50d7604ea627c5ef0bee097c5f18cd0947f04d429c85191f9908ee11d89c1189e0d842b48a3f148a15bc0db87b913cd313e11d8c2d149615a451f86b72c8e2822616c9c106ce29146168c9f138210448df45c98b925632616c4112b0d2f8e2b5856f03f607624e0cbe3196a291464d8c2d189e270489e8b809383104452289c1193630b44798b8093831a9c64d856b0d222702627c41106ed30b601f804118592f8e522856917c6313c006805722a623dc07d8c18989f2f8c607c35911e60d3c5c08a7097c71a4452286a7059e15a42b78be300b206ca5f1c6a70bee08ec5f18347082215ac3488a45059e3f442f7834f1412433c8814be3882215ac3488a450d4e0b3c7e882d1072e17bc2fb85e701ae41040408c0f17c60ca40ab872d06ee099c5254be3948a1a9c1cb869105a2035c82084110ad60b3c7e88be2981f291435383970d220b4406b9041082215ac1678fd106a22f8e04084110bde17dca6f8a0906ee099a4e0c2cf05a23f446ad8c2c847710442b5856f046a077411d837518fe313c4e0834f196927062b5856f082208d40ee823b06ea31fc0e08a45193e0c2c55689c106ce2faa4e0c56b082215bc11a81dd04760dd463f856903822f7ca998c4e8477303c4e090cf047607042b5856917be1a9c2fb8347148a0d8455687b98616069c631423b8d4e17dc4e083470696303c134856b0ade104411a81dd148a15a463b830b06ca0d845568aa91566082c316823b19a61ee24e0c56b0ade104411a81dd17c608d4208856b198607044e094de981f) (ReplayFast.packedGroup 6 0x764128805f00ba00ac018806100c61e2c40e88831d5a25b42e685cf0ae2317c5d295dd0e323d9c8d18447133e1214420851509e2255c1fa965892db0764128878b11063ab402f806309d600b4018896d0b6236847a0849b130a3d62634c9192d9624e24c2c02b1a8e00bc742875d0e4608ac78f496d974a4d1c304896d18be3f1a4b6c06100c626f44d786cf279a313423489568f17017c03184eb04a2201c4b6878b130a16c42ce8ba593165b2c4cac93118be24e24c5c91318be24624c2c75d00be0174030806318be173c0c68e5a92db1b3c2d5910a8f171acc3c5896d0b4a16c49a389a718be26f24b6c3712bba018403195ff0df20c244b685cd1e5d25b60308063268e3d9c0e985cf05fa317c268898a8f17018402f805d00c61c641b895dd0d6618142919365110e1da42aa846912da57fc37c8309130a4d1c7b381d30f16173c17e91a509a2187c4a249858a9e26124b6c06100c616942d89347134e31344a74267a68e25b2128c05f000a018412883710e862404192810b061e017c02e818d1bb10946493806100c60944480891d04ce1d4462f897112d2173c35885b10c064d1c4b686cf0c4a09d49d74267924e09444808267123b0c24189891d11a5099e493897506a2017c0308995064e023c14986af06a200bc018820f2432220c43e88071f7e0cb434195610de625b42d285a904cd265676f8369123b0a4c1cb425180be018416c830f064a0944be8897484a30184031875118be25c44b485cf0b623bba0ecc91d03b209423a6c5a504cf16244b4425198d2240402f8061061e0c941b780050216371c081946312c50766030805f123a31a4192836f260207641b28251123223b463b86c105121b4c02f802d0062018c2759793195236547798ca510d612643b8425183b22474320836f042e0944b73854d123a076412892eb042e19041b796e70a660d24353869506ca0d2c634802f006216743db887d210a5c1c298861b0b1654441fa8f7d132909461b2834b06de4c046348641042e1c2402f805d00c2018c098814502ba2e9486d874d20be3f3c29986990dc6099cac784e708a609443008c7c974b04c4030805f0c820dbc10b805d0012018c5d284850a3a4b3c43e9085258213dc29983f5257e45c43718fcf07a2563c22c866905092e9648688d924e60d1644187b683b324741b7930118d2085c02f805d005a00ac017803106820d1484489f50d2a1a7409881450a660764385859d031a05f4298861b0b16184c80c8995921a32ac4ca459d8e161d720ecc06100be0c940ec8c7717490766320805d000e0184031875118be0a142e7826304be11542ce81d8974b2e944764c7d80c2017c191802d006256e463b9019121a0c3446c4c7792320c344764c698dca0a6ca65836f00be00140308361064e0c04a31810c923b017c030897b123a45dca6592d12ada0d840a289d70eae23cc19389a30a3a0c4c782491d92f6247463482b698eb24744bd96cb127931c635893b698d3247419d9799052a24f2631c6bd2351313601780310c3e17342c34c3b8dd6023c14987108e3330ec0388c4d18c614fc29995dd080a14f44c78fa31f4a14b424495dd13ae1ae438c93e512b91c66aee89d70a2604c430881452b6224f462188f305160d548f5871898c730ec03885332bba14fc4bd4c5f8d865eca627c3671885313661d80710a66577429c853f1345310e04782932df530ee29995dd007a010c29f8fc1080a14e44d24c37808200fc354869b060d0f86020803d0bfa17c413343ab87c20eaa61ac61323f930ce2d28c31a5ce280a3ffc60d0ffd30be6218c3e9817302c61a47a3825a1e8a60fcfa5220d1e8e054818c831f04940c6404b831e012c3d487a3038a0c34a2642e98ad215ac1744c178ad215bc63a951718bd0b5e05d82d690930fdc4244c138bea17bc22e4c118e860dda607c6690eb92ffe391875c94bf15aca1785a90b622aaa03ccbff14be01e25ffc0792a2a314a5f7c2071ff910c62f785690bce15ac2e284310ce12f8e307835721312b161768c1694bf4d54a0d4a458c161adc834478f9a16445c67844ab99ea338c2558c308f07047c93d477b96e204d458b4753807e010c26d40ad8bea179c34880ac80f7153c3ab407980f2307c03d8753216e0534626475380f2307c03d8cdb0bea179c3488c4d015b057c0b0843d0159157e1f78c1c88230354a2a42e98cc61712056c72d220d01ee03c8c1f02c6313203cc07b00f232840f781eb191e433c634407b8abe01e4650811b00f630bc06780ad01de0ba420840ad80f232842b4856f054a02b2208c0cf006e335c03c8ca1023600942b5856d0f061e243c7900f07a644841eb8cd507a2129c08282d905b62f8c640407b8abe335c03c8ca10236009401f8a5f148a1e246078c33182200d43b7877b00f631a4157945b01de30ec066841117fe52e41158bef158a32e2208c56f0ada00ac3a9407b8abe335c607802514be01e4650811b1866304401a876f0ef629143c4803f01d21a9c2b7856d0d2200bc20882a505a203bc06680d1003e30ec03d8bff182652e2619ca450f1200fc03c8ca1023615a42b78c3318d200bc8648c3b01a203bc15281b6986729143c48c33191e00fc03c8ca128b630ec864802b21e130ce01f80791942046c8678c69055e516c0778c3b019a432402f94ef21de))) (q (ReplayFast.packedGroup 6 0xc4c1ad88bb8d9a1ae4050802b00622f3c4548611232e218e44188070de6566c2d288af25ce41a445b4861814222ec40fd23f10fa3dd473647198db21ae4909460d9f7e3dd4c12457584ea43b4a8c44a3805e00c430f858a867743b439b43238c4e192a133c537123e5dc20ecc6b72341028605086af0646076413389012f32249c19d88d31f420d7c0d3830d05125d5a133c1d904ce0c8a0ecc1d900c2017c02e806309461c6436692a10ae9128e19180a103b2183425188f92e3e221443e8f75103e23f4a949401122d207e88a91f9157e470448285a525ce2452251c60d0646028401580310676231c7d081a7110a264488a88fd25ca16c4251460d81420d743064755805600c41ff852b289118361878323014207648a38883100e1b348ec45758142184c35787130696532c6218c808647076405086af00be01740308063243221f47ba83230e3245ea191c1d901421abc90c88890ed6220c403835d0d9a0c8c9568499805e00c448989170c2e161c23085a512ba1bca191c06100be0c940ec80a10d5e486443e8f750e161cbc02e86450c4e09d4a8c8755050a1ccc75888f906762572128c6cd2a8502860ec80a10d9a25d4359805f00ba01840318251127231a433f871911da45ec1498891072e201c91a42518142094447682a986c22612128c1d9014225d4397805f005a00c403082a506260c9c3ab8d971dea1264657831303b21b3435986fd005e126c7c0912d10da246443092d1055239e2050c0a106460944a9d80a10646018402f8251054a0c9c0d3802f0aea0c4c1ac8e748aeb00b40178031062639ec73b8d8b0e4639e424d8365124d0976310802b00620972128c05f00ba00b40158251130a233c297818d02f9094635881d90d9a017c02e806100c615d4467836312465e6447e871905261cd41cb88910612201c37991d704a115d6310802b006214bc4e844a3979e245a191cc5f01422534191960311bd0c8e62f81d912d21acc37e805f005a00c403082a50cfe0c4c1ac832712620d9464c8ee11b26532c24c912d122509761ff8529087909462d29347129d028663b83230946317c0ec805f00ba018403180a10d9a2e9412896e1132d0286191839d00c2017c251832503b20174050825d050a0c3c015802f006239dc69a82271d4d0976b6f891681430c8c030805f09460c94016802f01420d9c16640a1873a018402f8325005600bc01880630aea231c1878e771a6a089c11584eb014209722bac02f0062069c4ae8e768647128c62f805f005600bc018806112d22404bcc89270676234c191830d06b2069c6938e771cea39ec20c87231cf1128e251857484cf1ac40ec86cd00c2017c02e80630e32247439a8891100e1bcc8eb85a504cd15d662f89692ada313c493953b11a5128e62f81d9191a313cab6892d190e018402f805d00c61c64420881d0ff6207c88a84850d66076436686fd0ac20e743069809238215d425188630b4a0aa4470492d91b219fc49648e1a68e2382646cc5f03b2017c018806304a2313c29684eb0a423cf41ce8c87926219fc46f4c7798ee076436689750a42321a12ec52104ba3d6c3348ece990f018402f805d00c61c647c881d898ef25d402f806118d20cec1918c7703b21cbc02f806309d61d5c77f4c819f421c4c63fc357119531f646f85b111cd0cee14a833a98eb069cbe94c4da2ee0a6c84081d30dd23e7a614c30f06fd269e2d589a693af185c2c549d187f610f24dec5612209268e1148e6e933f060c0bf8db6931f35840c08d4e930b310caa4497b851a0d4435792c892db38041598e2092bb0c3c18988c692a7052cb2b45279bb61d0c6f144e79bb635646d744e3a81213ca1dfc4e31c31094610b97aa83b3017c02e806100c60764128813b12f631d449e871912a6267c1a589bd054a0a4c4c2830906ce275c2738513259e220c43e8807210a566c4c78c3b077e268a273c08f12f604ec02e806109ce149c4ae952912da274414282751da5139e02f80631a123d847ad84bf09cd26f64a9806100be094447983270626017c03184eb1dfd267e4a981d904a231d449e8c4311e60d34479805f00c20c9c1898ee8930b23cc1498c2892a70764128893d18ea25ec02f802f00c613ac3ab8c5f069e26cc4a98723188639f40d388f292a7017c016803100c2313c479832712570c4cadc425183b2094449580050006254c2a6814a92a70014001814b12a625b602f806309d5254eaee890100be001408584512f6e258a495c1d904a2017c002800300c6052c4a9810b09d61534228892b00be0174482853d031a3962495d6cb2f6e24aa4a9c0050006468c0a5425d805600c412e44518dc64c4a12ec5211a8a3cf2128c25100be018c275805f00ba063472e425183b20944017803108a21d4412e8c690a46486c47c8857110621f4403952911fa254c48286d123f23e044898e39118d254e7d18fcb12190976128805f00c61d4402e80610e320974a94805f00c613ac017803100c25fec49c89bd12ae0d3c36797ad135e185c230832706d223b43c5c3131dc509761b895dd268e3d9c0e9866504b911460ec825100be0174015803100c2018c3c589352d96245caee83710e3213ac4b68c5f139226144a98c4d0c3e3d9c223845108712616923854d133525b6b65891700c2018c2e789ab268e26e42d48f2e8f17) (q (ReplayFast.packedGroup 6 0xe5a016c02d005e00c4010808f0b12169423086170946082c135800306ba184c00486fb126a248c314878b27b6214c33c87650f5e2d049d08716805b00bc018802108c2185c135800306ba184c016805d2c8e1c4c48b888905261daca0b839680bb1abc001402d805e00c4010808f0b121694135800306ba18a43c593db10a619f4bcf400985520082001c021011e00b4017912f000624e40048c6912e9002600180a1117e00841498c43072e0d2c184925b0006008410880a1117e017400489af0d620a4c1cb830918860d2c10987e30fc2201c7cb832d0d061bd202ec00304ba08444ab80a1117e017403189c908fe1d74234826f1d9908460018021011e128c108952913910976050911c8423000c05088bf04de000c4d780a10c8a017403080630b9e0a0c3ae821083b317f421c405f9ad208dc74840218042028444e800311da00ae35790b28043018402f832700ba018c189818d09d6389a002c0210142230c2d285a92bda22da001c0a1223a02840018fb303b20014015802f1d8234cc1158e728007001401581d90fd2317c38180a100be01740168003000e018403186190c6619c42f1953f214e172c8cc84430bfe087c19f818d02e5076600280610fd2018c62f87510b9e028402e8283130a3ecc0ec805f064e56bc63e41d9805600bc7388d3104563afa002c3670009075e0508fb2800b0d94430850b03ae0764296800483b3018c62f80610b96017c193870b132a232c5018313113100161b280050006052c28587e922fe218a0ebc50b10c221341b2805f00c613ac0ec81d7115e45fc3f441d7800e018405081d70fd21b9402f8327000a0974b8d810d06061a5414386a92e221c942f5850f041e04c419a87d5100e22ac62f80a10e99142e430884d06ca0d2c02f80630e4613ac0ec88bb1f4a1fa4030805f064e001c05081d704ba1d443728c5f000a043417e83030e860a1c354850b02620cbc3ea880711561d363a688b49157317c3a688df2d2a26aa3a6c6b10e9a22acaff8d9d12c522ee02e872306ca017c0028003031a254a430c3650fd2028402f805d000a000c31c88610ea21c8c053818d12a61fa402e806304ba1534202847f08bd21863f4917f0fd221343728365275a2184457c0050006052c431486180be01740c68061064e2184465486380be018c274805d031a018402f832710c604d46fd47db8fb622a2455d5ff128922a61fb85172189218e46c8861862638b2426c3650fd2317c050800700c2018c0ea88610dc257b42e78373109921861b2806100be0c9c1a587e918be1c2c03185cb10c218643a886330cda09a44ae88a910c6265446588f9140616a4868486392ba218ca8588c69153018c62f80610b96028445a88b7113316a47834863a71644e2430c36500c2017c1938861113225744314899926a245cb65897090c7018c62f80610b963c1c3a689a690c30284030836500be0c9c031872309d607644ae970d1156234cb4a8970903f1afc96147e98042317c4d98861103e069c3f448618042317c4d980a111860d9c1b288f30fa224f240fc0210142230c135911d005e39a41ac87e9930a23ca3a6c5b10b5226e22f1c6190c6619b2108c5b11db9083628d93a680a7202c2f140218fd2008402982110e99014e010820d0fd2014cb1d881f11cd00863f48c5f00a600849b58861132a58ec40f88de90c3014c9b587e918be0084bcc96951316313c46f481f86c626123a6c6cd0fd2317c1068053005a00ac4d5893511ce1584358828b0e9a5aec1a5888f1f2e431c4b881312aee05ec296899a8fd3008410689c900a609bc3668021041a2724029862f26d658ecb5d89af11da224c04788250f1700bc01891a50b121804aaf4755811e3eda3a6c28b263d0836029820d0c5e00ac018874d069626144698bcf119e1484bc3474d80a61b3438cd6bb093309ac3f4421186ce2612106d63b00a50766030805f064e00b401888cb1256249a029c053130a008405088bf06ce014e050889d06b2014a075c39d1e85014e02980a1113a017c0308063064e13ac3c540538142008445f83650142238445540218142014c31381d909321d34455881f113a02847d08885104a1ecc88a835f11320174322806104fe1814016802b004200bc13a93db29a61c642d28211041a1d5445a81a71f1634946c48399293203acb2d481f8142023c25188b50b624f6a3aac02f006258923a6c0530c4e09b40ec84991cda181401580311126223c41287650c9a5d4c2328513086d1c66050802f0062192c8ad85a52c4a22d224cc6ad0d721adc251896883b3014c31384990c0a00bc0188893111e20943b28ead128211a48d081d90c921ab43a6449980a6181431380a12fd239b445488ab115e11a48cb8885104a19242d280a10a7e42e497388b680a71c643aa861109320284029881f11a622ac1af86cd2dd1014e3aa840d0932002415480a1115625a45f189268013014c002800300125d8240fc6bb11a51d5624c87192a52250238cc9710933218438c86b90142207c45086cd2d76224444788070eca12648cb94d711fa1d54486481f903e028435c86cd12020a4c621839706960c2445d861310c64862480c8e111760d6c63f48e18142229433f889c91771b34b4496ba903f0a6c40f8c43072e0d2c184923f10fa3dd436696bb1175207e40f80a1113a) (ReplayFast.packedGroup 6 0x106e35a92de876f1b1cae843b58d625552158d43100f1081600183f3040a43ea13fc0cf01dd08be1c694a28323023ca2b41018eca3e5c14593690baa0cb204ec363299500ce01e804308b614cc43d809d02021544202845d29e217cc31a863b006622f44c484950e72224444787fb1f2e1d940c889cd2f564d1449b938311d506460c8822f0d7225ca117d1a112aa10d41ca923312e5064629189728067010c01e845b02021544202887b04fe10d404e94f108ba17cc3118033032214cc85c8893111e1d9411788911022209480a86d50022016c1d682b1131a23044bb8fc30c1209b41db884e85631b0c1da427f807a010c43d809d08b604042a8840508ba17cc3118033032214cc85c8893111e1d9411788950ed2209436a85630022016c1d4827f08d2181c2ac86490a4216942d38977237a25aa13fc94712b2250cbd59345090624948f388d0845f3ab4302871306961b5461a8929028a22020c8c09d0202010c01e845b0aa2101422e863b130e5fa44478765032208bc4df4191813a010c01e845b02021544202845d0c76261cbf48893104a53c445c887b0022016c0c88951086a0ed436183ac806702740808043007a116c2a8840508ba18ec2f994f110f614cc35686770cfa00cc45c9093111e1d9411789bf0e5a0d2c98f97ab140508be756896e806719dc04e8101008600f422d8551080a117431194f10a66424c4498825006622c4117894708d2181c832422f8cee010c01e845b0a660274849888f0eca1ab408083b5131a3ab44b24033808600f422d8533013a04042a8840508ba17cca78887b045e19dc84988950ed2223c3b280331d5a250c23485250ab100ce33b9093111e3e5c01988c12f564d144539383113d00ce33b909311261ecc33e86ad00661cb4bd5934506964c7c4668f6f05620292019c959113611a4019852112ed08be33b8043007a116c299809d2126224c41287b30d5a04042a8840508ba18d431185f329e221ec21d808d076a09fc4608609041609b4117864b034a16942d38585136109fe33b85332126223c3b288931d5a181435d841b115a23548e8820b04fe24a4387897c883719f433b85330262140c430841b11590ed6021803d08b604042a8840510f610eca7896cd007a00fc7d6815902ca0de42734101820202741da8fa5129600f4021845b0a66259c2908f92876b04041da85170a2a250a1dac101013a00f4021845b0a6622941da83f70bc246bc49448a5807a010c43d88a5113240d2452c05700aa063444ec7571cc1178e6eb817f1af1178609a92d921890ed649281352db64b6493c85e2837f1b9cb2241018202010c01e83fb08ba18ec31185f310f610eca7884351db23e9404e86fd08b614cc008805b075a0ed44ce88bd092a25cc24285630daa1ce4bf18891111e41547cb92c11f3204c40df8936876b0ed44498736876b10d4008805b075a0ed44cc896f090a5b6cbf18933137e0efe1b29404876b1ecc21a801100b60eb421d90b9111e1d9413f8ead076a22cc4d09405069654b213fc8ad104a405402a804300b209fc304826d109e3b241dbc5910c950ed685c888f20aa224436a85630dfa3e6c24292c12db613c409885e1037e229c04681bf12765014136834b2afd06fe01e803f23a206fc0b2914e837f50141a3920511dd04067d28101037b06f428c851512ed06f64b385231341040601e804310f6016c01f8057113a3b643ad409d813a3e944d287af013a3e944558643118a00f4021887b114a41f44ec409d915618d44ea8643118a015c02a805900b60634141826f077d00ce0218041006600f401f8dd11d3e3d1c6b980ff020206fc0de83b5076e027480d48ab807a010c43d845b0a6611741fd840512c215444d28517114a2764923897e914b229444c872c914b015c02a800d001600f401f836502963caa450c0550016025a44cc057008600fc02d8898913b1c9444cc68d0d2640aa43dc5e50bd61172431cd1f1ca2105472348619f5e0514494484d8c3a4d123f4c05700aa06323d7c51512fd1e2e420939b21c51d3675690252fd1051e001821b028d1beebea914d040a11cc31a83fb08b254d41f389f285e30bc435546a388ae114c2ff42d3811e0b4a330d3270319178e340868910f61cd22c4c5bf226d15f600194928a170e1c1ea83a2894707fc35582bd267e15f42e794770c6228ca055c02301561d8a230c1292bdd10e62208656880317b42f485e70bca0fa47f8439780063f1433385c6866b14fc7d49134855300940118d0c84bb1b449e1421188d2075e8cd85350ed9029630493aa814354ec5d0408bacfe1efa040d3472545018e00186a321ba422a030c34f27060c4c9a7405d85120c3440f402f80061a743548a492ea2007a016c08f05320b52010c15302a2047c06e810b0f06198404094cb1f4a052a004c219014a022a003c3631f6d001600b84012eca504421e4003814200b4001802f1169000e00186b7014200b401088a100c2001c0ea8009114a0014811886d2a1900860018009014200b4452835100420a4c1cb8309005e22d4018d35f228d00be0018009014200b44528351004200bc01884610c02185c0eb820f00b900b6016826b00060d74004802100c624c48998309072e0a4c18788f880c7082c135800306ba184c02ed465004221f44448fbf0ed60cb41bf82870612)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55417e47818c7e117c22d840307a10bf64b688368337066c0db856f0d5502ae1b882fc813f02ac3c0809e92db25b415682af1c0520de41b8d81055635fa6e8c0b925b5370634d946a9afb37ac0bf8dc09a9b35346be40f5804a03d26d5c11b022e36aa6e3c3db074536fe16280969a9b35ec0bf8d4c9b6f3fb4a7583729a27344c0598e169b5f37946d4cd6302fe36e2641c1fd04060b4a328cd531b52061470e464f8ca21744327416b8c0a1abc0b549d193a211fa2fcc5e90bf210ea35bd1470d6e320a065c0a30195369671d837d1c59021610c808504c136862e68eb700e1005600a81b29b3b0d9c3ae4d9790de464a082c0cf020936562b785e70d4e4a641694d93817a34ca6c5c25926fd35ce12c837299b7186cbec4cd999b633626b4c12309d13586096949a9ab310342984d5187b644223bfc075070e1dfa6a7c7430ead0bc6178810a9a9707940f981ef1d19351e74b81e31d6135169a180969a8707dc0ea4933853624ca6a0c4851ee534f62428ba49a7714dc95290d4933f0fdc7f542f189760bc24c7cd3b133e263a69dcd511b4a06146f14d399a7234ec6a584131a8134ee20a84171e8934e679d8d4308323d5269acd49082a3d0a2ebc5d7252915d618785749a670fa423f4aeb86ae083c3098aeb065934c609a90851f7e49747bd4d2f811e15ac37493868afb04ac063857c80c71a9c0314d2ba50a41ca342c6ff08d20fdc326885320aa1a141904d2786b61eda692d5dd0eb5347e0cc81b09a1b004c0534d0ba6c24f7a684c08f248534062428c4f8d6659e20fdd37f03f6313a67ad7e90a763ea2678c5211eb533a672184191a35338e2f3872499c30fec31d845c99bf00fc02082fc99bb01040fd80708337066c0db4cdb8a6e14ec5484cd9954214d454b4cd78d7a1b0455449a39a76268c112822b1a5d268e4d18d2a932f265c40f4cd5844e34e2050ca8f01422c9a669c53f0a7a14e45db423b8bda179411d42dd8db20b72668ca6705122aea667c257088a17fa664c51709e91c36047829506c6533a2e9c5d30cf61c342784cc38c6a4fe265cc297036532d683a8dce8c8f14d4aff86470aa932c624488c6851f1abc1474cafa69e4b4a656c08f06c64272654c28b069a0cb2205c40908153296032831c99471b4496e4c8d82623232650c6b10fe6201c2bb86f3193f069418482ce99375a848c74c958c0e11a43284c91890a323e1ce91a725c5323630486ff041618a4136864d10a64154bb78320990f12f42704c818c4e083c13a834f0e661eb499288512bad31fe036925098bf3fe462f8fd098fb348c72584151ca90806100820705a531de23c8279014631a643d8670937b0a2c4de4c5f8b6e5ca2627cb41059e0a5c0ea48398c0e2094aeb8838989b02cca4b4c43a276212a61ac3470f1a1a9c151894e82030d5408048b989123e8c2a480031171175e2ec85d72e692f8ea4a810c8eff526420a877e92c705144b14a1384ea09ac5094ba5946614dc8ff4b81946614dcb6b47378a6e28cc39a873710424c1a5a0c293059d2c060ad8fa495cf07f41674a338a6e22548bd432f8d120cba4e4c3650a611eb6107862704ea1eb4abf44d58756517c6df84d49373455c05b8f02936703a418482d092af0d444d9465383ea58ca2dfc07d012d072e0e585bf2d65101e374863b2c8a42ec1e792e703a207ec00186a1120a101c819846307e202f40418fab0ca6187ca574003a5ce42ec0fd81d1079e1ba431d964512ae1354bb681090246237c00184629367181438b89b1ac8622224d7c3fb27e202ec81b845c935714bc04a935c934f1bfcbe7499daee653c24cdc0d92b2d15fe2bf8e06932f1f1488a8f8a932b0ae48a0823293170d6c1a88a6093131e2413f400380063fea4c2c003170125f600191e892eb000c573440b8006102a4b8c0031a7925a60018f7092c7000cab5495d80064902123c003048d255e001978c92a7000c991494f800641da4a6c0032eb5251600195b2853f000c14f49418006553a49ec0032dc924e60019726926b000c8054933800659aa498c0032d5924b600190f6924f000caa849238006414a0a4c0030291247e00194e6923b000ca01491980064f7248bc00320a1245600193c49227000c94e490d80064b5a482c00322cd2406001916891fb000c8b048f9800645aa479c00322c923b6001904a91cf000c87d48e180063daa46fc00320d92366001904091a7000c7b448d180063fba467c0031fc5007e001801e80e3000c03848cb8c6659b2463c7052e25230e352869b0d421a4cba448bf832e545c94c861729f510862448420841b1af41064661825619823dac2952129051e2fd87b4810f021c0a342118a2e084245dc70921610f162b783c49173152468048b78d6648ca45ac54324c517861a985e084a31ac412848b3811e3f6213fc11704fd0ee61ea83b88013101c0044007811e001a458c35d1fd122be1b58c4c88a3152c22848ab89165d42453c54d1601229604795a2913f023c927489b811e4882440c08f27110b3e04782ce85ab023c16a42d1811e0b42364c08f0d9121a62a58f5290c3023c9bd420d8ea20832427c6cf27991ed62f691f08e731ac43da470f8c6a5372363c4a726910b2637382c88c97023c7fb4649811e3f5a311c6b11cfd178635f8ca28bab1aec43445858c2e540a24ac6b52729) (q (ReplayFast.packedGroup 6 0x16a453d4245848a1a442f3872d1dea01e41ca8cdb048a1a442f3872d1c9e441c44e4ef58eb2316a727c97d04890f0e3138fbb09f1091612283c29c0b393c72b424592ba09124dec701137933d6234852119e90916122875b1cb914163ad872a848b09141e1c55119a63962122cef5213a023c12283c316662a5c1a68e3487873bd484e869313ee1864a0287030a7a39641e185050c6a11cc7818cdb21f202549fe845d028e095c71e42459dea427404782451c6a0d641a78a64878738d472c8e3d0a0a0de431a824f216a0854b8a8e19123a0df41c98e27088e0f2c1e194770cdd091684e869313ee186404794050e0614ec71a8e590a0a18d42ff8e3d06f2091410a8e19036e08947024f3b8d7225e2797c34f16493cae10a91aa9e3f1d5c6d74e4f9c9e396223ec47d08f601c2779c6551de53c1e711837d1c293bd63ab8e5c9c9f154c7274ef38cba16fe06185be9dbb42344478f970eca2baa736c6551cd93b262f585f10ce1376e31a84731bb64532621c30f18853a7e57a9799167939fe58797991595300603c841908263002218c5ef0bce10c433545d78a6e14542eb4e6f8d9a0a2cbbe8f808baf12142eb4e6d8cba17fa72ace7f141e146450a4e4b87e60fbc3374df78c6a118a6f2c6b50d662a326edd4db08b917662a285d89b9f00f4021845a9b3b074400f4d7d890a457a6bdc2c51b5d09e613b827900e135c630690868bb33de497f888f0bb2435251fc5390a321c5e51f867d144d174e38b85d30e29359e37e86d523ca42e2689cb6d073a2f1a683c61b2d9110fe30d847d012a10fc3384c7187921292626c30b1885307e8a4882697ff0a341458a54933714545ea49758a322e523c7c78f087524e61fd91808127024c41fc6450f2f171ca3f90c109d51e3e1fe960a8f0f1224ad844239cc239542a98e6285531d6c8c1424f848a093c2ff40938126108c1544721a30214c2154c2a92252024a154c09302d20aa22e6d1cf0e2d10d66b88dcf02fe37da178cd7d1acd0aa6049815d086a024c0b882f107e6307432294ab107e04bc09185cd1caa11a415445cd8c8a0bc41f994ab00d617343738123107e51fca36932d20c618ec30f8721089a137c3508e6d1fe51c861788e6f295515fe1c383d507790aa66bd82a91caa387c6c38e2d1a4637946dc8c4d03de00dc3be8d510f0e392ca2d857e85e31c8421a809307de13ac09194ad02ba0bc2390c435012605a47f044358126108e3228bfe83375c8c49c40938c8a066c21a84230f1e503c03c83951c86338c0498d06886b10d409187210336497ca558fe08e4310d40919432886b497c39084350336307c73047218846066c32291f3107e1c8221ad25f0c8a066c3cb899b084652ac41f8057025204bc30f976518e205646d78e8d016e12dc25e8453117625d421a83692672376a638c61f2681266e8f9883e8f2f108c390c19b1fc1108e9b7819b1db90bc6746844d1b5d066e322875b292a0bc435285690d3219146ce86910d3e066ca3f8ef90eb61d0c524842302b21e5a211d47f1df201e41ca86450e420fbc23f84eb0846048c09488368e4315a468942f19f4a497c322875b292a51fc322875b0dc61c146ce87430e823b243ae899b06ca1c848f181750b7e0bc44c7870505fa0fec6db42f18dc61c14091936105e1024e4be9106800b024c00242c98d9e31c2001c0030591076e0ed8e9e9b2f46246cb4d3d8a2a34f235bc60b0d6d2c065808fa298ef18dc63b4c818c0e3202777c1e126652dd65ba845e820b045c0824d838dca360a4bac3fd2e49129631a84a4915721a44ba4403880622aa770c6292be124c61b0893096971acc5a549358e0e24d2496c70712593afe75f8a210a32286a76ec2751c3d338e3488ce29d9b4674a4e84de88bf17d42f7845e9d931c743ae49d182b2274275fc5150a4628d2758c5fd0346237a68cd79915d933a6818903b0645218e4318d1919d13a9e0a285509d3f4dfc0ee8297059d3a661fd887b08693a5e0fe8db49d23031ca364de1a6ce19326daccb9037134466f08db50302397a687cd111a1e060469040a5834a0292746cde51b7206047314d8f817e3be26b1cdb91cc606146b14ccf999e3eaa68cc41708263462155c2ab1b1d3a161f58d1f875651e422e45819a3e16042ff4e7f8a4a145c51a4d8d842a391a281c5032af13626033831c856706740ea42ab856636341558d889cf31a4435386a511f139de0f28e989ce7256428b89a08bc7178c6fe4e719b4a387a6c8c4531b2139be0918dae9cdb09547d54e698c8a1d72733cf791051396e15283689ca30fec310843a9c8f0dcc10f829d2fc107662f681d8833f168ca89819f1fb5390e2f385f5086938e62f385f5087932e61688cb9059920de35386a5106d385e48f82d095cb1b4436986cf15c9381e2348a608567363c15982ad1ccd380670d8e3706fa38a26f5d5e52a9a0dca5bad41918251be62d885ab16e91bde37b86770df1376e48f82d29b5706640db42c5a9060b140a54d8f9cd23a8c1578d8e9b070db49814d818c8a5ed42d88aa29aff5b1c326496d92da35fc6c082ab1b05369e30e93729af736ac6bd81191b01346e1e898009a2719142b585c5217d322e01c80371b4d318668980b50162346a5fbc0172b910cf619e86aa91b32fdc645822b18c120de07388d885fb577405b415582b2) (ReplayFast.packedGroup 6 0x15bca8b86a705aa42b40978c52817710c405d8bfd185e10c62fa807b0d4a56c405d8c5b0e461d746838530817715a42b78907017631143538e788177316c174807b0bea1a94ad8872080f701ec05d843102d2059c0ee90cf181110c603d80bb18b607763348c0f0a5e430a05dc0bb02ce058c03d80f782a60314987818d106e0024adf40bb80f610c486786a703ba02ec16785e70d221c9c4c280f7202221946088c4a81ef01ec21881dd0176179c34887270a5a14bc4c28c4b0e8603dc0b982d706ee154460984d110c903de2378b7518a502ee03d856f0ada080c2e4816d02ae049c85680f7003e23cc05d800904f517260ee843100f6433c2978f932cd22fcc0ad8c0a886323e462d41dd8b9201ec218816f219e17dc81a86a705a617bc2f381dc8bef15a42b5931918b510c60ae817100f605bc5628e73185a40d410185ef0bee179c335956f086130b62b4856b197e4c6467e469f990a311203dc07b02c61a7a5fac3f318391a7e34f8c4500f61a7c0b68c8491f3353c625469f82de01ee653925f194e1a9c2b4856f00f649c40d982d52d16311203dc07b0b931c8c62d407b994e1a6435286a70d3e1a4403d85c9130a054c0b38bf51ad2524447c4bf582ce1a9c2b4856b0b8a2ff416a8bf497fb1a9c2b4856f199606da03dcca7185a179c2f78e4b17fa1724622812f00f613a2616c75d17fb17246228c970b92261461686a717f9325e2e48ca70ad215ac1f994771889172665385c9194e325c783815d206d3c1e65385ef0bce04bc3ae8e4b09d5325e0b88c970b9349c42e44ca78d4e15a42b7903b18a6059c78382d1036e2364113837d194d40f62b4856b29764d542e54f078d4e3c1c3308c2d05a940ee0b48c52a06f1a9c81b5035a06a1c8281bc2d30bee1a9c6a792eca06b1a646a796f50ead32166428bf29e0f1a9c2b4856f120e39e616a94229ce7080c34c86a50d4e1a7c3489321251e23e20eec66b03b92c862b4856b287e2c82665cc2d05a12ff616a8bfc886336c413e806908612c862b4856b1641252e73985190a4a252a639cf0719e5319e1a78a669843308403c4c09999630241158c72987f03046df4bfd8b2e332a5fac8d90b2e089a112c22504522fd2113cbfd044e319a610c49b18411c8603c83950bea179c3904c2d80f20e542f3856f03fe4a622cbc35d0b2d302e2378c0a958b1a6434f8041185a2b1473c47218e461c825f9cc3f189208ac5f9499d8c862672815c05b00aa11fa811c4e10489406e30c93c09ad317bc2f38d6893e7016c02c89f2a0331bac69684cb2001405e9d28ff09ff71b948004e6b9d925e3a229c4530c6a1134a6d867099c343fc7fd45cf8b8a39ac2e788cf07e23382809c47d1c49402e2f6819d03a935a62608d689d1f172c3374d479d1e351a7fdd06f0aa135a67258d68860f0c1c1804ff7ae9e5c427f9d6530e493fc633993530ce13fbe30d96849ea73d4c7134f4f87a2051a7a0c09309c139de5e783fb206e376a613c6eb06051a8e12b86a294bf1b349cf86f485471b4c15141ddae7a309c52f41d583ba0752712c5ed2249162631a8fd50ce107762c481dc960707cc73b45538aa6389226dc6a909b50a8e3678b0281cf0a8c0734f39803e2414b874e7d862639f24edc31313b5130e261913087bf0f7c7a783dd1e7136666cc8ee288bf116c22f84d287bf0f6c1ef8f40880f15ac2034fed84ea58e273ec30f14a136666cc82af1cf93fae2708e5c9fd30c3c5294ca580ce32927f1c1a70c1e08ca66fc05900ae0c9c66f4d7f88d235fc2ac4fe18616579a7c6d1491f193f765428a672d962952577cb932d962bba7ecd74d2bfd3f5e29a8d9c8dfb1bf4317820b20ad3f3ebd18aa89f9b00f40218df69f9728dc5e981c115e90f0e24383c285030a0433547bdad76404c3de4d9d86260c3c52a43cb8dd2597c03f83cb1b393f1e31692889f8b09ac105822c9f835a3477f4fbb95c25b2c5c34fb7af322b5a7a2d1bd1689359e2b18d668c9b4e4c326808d07ea5eea2dac5b51719085610a8f449f670a4c16942c1a2020b02770c26f0c0e3b822decb532d962b221e3c5bd078d043e090810e9f5f2f3c81b84a4860f564c183409f8906027a7d6c6130e2505ae2d5816a8c9f119432743c7878e597a360c76511611a1e10b827a813f1b043434035806a027a2f8c5eb0be219aa724ce492f1d3ea6532813515213e7e889861904f93a3e0f281ef1d1d396e011900f0f12396cb14499b811e34b4ba4497592ea148c4cd4f9998fe4db2281c0e50a0536266da82bd037101be0378c7f1b1211fa7c9c6a7219e0b524bac97517513e465858525164937d644f8bf71c2d35be6fa8dcd02fe35ba7bec1992a2d3de61f4959c91a32344a5e4f738bd617c43374f71818e3f4a783cf0712ee3c1c29089589edf18643954f6b88e618d4a4794149ed30a4c1684f078a4614944a14d91849e0de2668c5ed0be619ba32fcf071c5d115e22b80bb0cbe3642491c92305a10cc61988f1a97ff2ffc6684e4d8d5e54ba694c49b1b4533566948e7d19aa3ae2706ce0d1c993d6631096849cd701a4be34d2d811e4e1a14ec29d060534a66948d2d045639aa694c229044a34a27aad2ab2f522eb27a9c1191b653d1e31b893487c70fa41f1839289431acc2504f45839e098279ecb172f322b4a77ac5ed04c1393e35886f2913b))) (q (ReplayFast.packedGroup 6 0x324c637836d16c62b22649cc9116ca09bc1a5836516ce1d743029465111218fc3b592f918522b22648cb65046a2c34642969514ea0d9c5b28b0d046a1384137834f04fa3ae25b1d03916c618e4370830f04de4ddc1c24c8f8ea23faa642ca0d18e700ac5b34c6f98de31cc1a78b0d29fa0d745b397452a7e07245a94c7389c23c2a637ca7518de0d647174c6f94ea0d6453a83130cc23b7a635c7b716a5316e444876b110a1ecc1168c9f06fd316698a910a98ab18c42db97cc85c3084c36d81c105c1314e90e9568885b0d7490c827520f5109621684250bfd312e35793d68be30fcc2f88e449893477c6ab4c45a39a22d217fc69505fd310650b8a812a6e2dea61ecaf32d962cea61dc08f2a8d30d66ad93cb05a130c6adf95172b520b3a617c5cb0cd530b646f8ef1003d3096240963498470f3c81990e708b617ac03286a6984358840ae92f6983b0d8444f4c198a8a5b6c09a83f70d02485a60bc5451082208444a9134982b3edc58e4c1384ea58da608c5a50b5630c2607cb0b18175e6456346a38d0e195a03cc0790d45114e03c8452981301e480c4c0780f239da602c07919c1300603c969c898701e4261410f80f2043a5fec0791f3d2fe603c8d8897e701e4a444be180f2364222bc07908ad266e03c899a96eb01e4bf24b6b80f23caa590c0791bb516fe03c85be958b01e47364a4580f234b24f9c0791de5093e03c824e935f01e4a45498580f2333a2c0c0790b0125f603c8d4492e301e46db408580f202124b4c0791a15253e03c8cb0887301e421c48bb80f222ea4a6c07917c1128e03c84a2918f01e4463493180f230ea483c07912d11c4603c871091f301e48f148f380f23ffa46cc079129d22fe03c894c913701e4b03488180f253a2432c0792a21096e03c825a906f01e487c470f80f21c3a3fac079113501f603c807c8f7b01e4a3d40e380f2038a3d6c07929811dfe03c946e857b01e415e42e380f20b8a32bc0790cad134e03c84d28ec701e49b0472180f24bba35ec07911011aae03c930c8d4f01e47d540d980f20362352c07920191a7e03c8fe6897f01e425f45ff80f217fa34cc0790d551a4610991b48d0b3eec5944649972229145c9463d80f24f4a2fbc6172a3d117603c86350bda17f422e433d80f21c1439e833c8813005c00e840911a51176229845c8b5f1b3c18a85af0de517d66d68e588bdf4d1c50145e786263fa20eacd4303a90f0e2a083c28b930d347f0456f8c5e1ef22b5ce4908b515a67b586728a530d4451f419b8d52066a05dc5150175090e121900a89cb0d3473744ab8a7a49ba23ac34f0f590a8e36682a2842b18f410a443d8a523d62218c6af1bc90ba62128f78856314546804227811e24c2112c6070d0907b60128d5082ab11d44d7413b8e1230d205dc6bd192102b60a7815480f71af46474079815a016c02b84eb015a089c03d8079072a17d42f38691017604ec396923702c2054421e8c21216e12ac28b8966827702b405d807b044e01e41ca8c73037a38e40a790b6815b089c03d8079072a17d42f3869103da02b4096813b05621cb491b816102a210f4a3f927109d608944b8943307a630946778c0719ce30f424d877e8563089c056812d286601ec4be81ed00f20e5472191068277089cb6080ad83da089c03d8079072a17d42f380ad02760ac491b843d044a33e2158c2b103da01ec4be8079072a336c88342b183da02b46108b21015a04ec67c40ad80f625f40f6822700f20e54056413b8ad615a42e2807b03da089c03c83950bea179c3488c2105621cb4671934506ca48dcb88834b05d210f4600813b14e639bc58542b183da308403d897d044e01e41ca86a70ad215bc8838e431c72241c27281650c9230645468519150907b605d807b12fa07b4113812d0bde179c27590d71c9507b603d8bf91a06089c03c83950bea179c0f6815f087a30147488431082a33b20f6c07b1a06089c0968079072a17bc2fa8569184651fc93884eb09c22c844b883ef094e33947218ced08620ac4234846b03da2f2408d8d411c8a153c09d456d823e4db2113c079072a15a42b5856f044e0164020804313e6310462c93291351089e03d8079072a15a42f3856f18a615b41138e4307de307493884eb182a4c7494c812f093631646ca928728162a1a113c56d0b92089603d85690ad60894290851712fa089a2e4cc5324e24c7462c41ed807601e403d8d0307ba00a41ca8415077230143fa876303e207b460b8c93117e31ba113cb910b522e4a112c07b00f215a42b582250a2a25f4113456d80f63152255c04313e601042b5932f12a110c62b585690df22ddc2d48b7c844f344c2d48b6a844b15a42b5942683bb2d5c5228b58817733cc03dc0bb0fd201ea05dc07b00ae016c275807b00b215bc2b480bb0366015c02a805b19fa1c8c2978dbf17e502ee03d805700b613ac03d8cfd11f227cc0218041007e1a64352856b14923a0c2558c41130d01ee03d80bb02da05bc0b181dc81ef349413e40bb80f6058c03d80bb02de1a7a05dc16d00f701ec05d816701ed02ee03d80bb02ce10c45fe88d9044a089a218d03d00f502ee0b4807b817610c403d81dda19e2fca03dc5f500f61a94ad880bb18b607743904431817615a42b7951702e210c460c86a7130a17dc16a8079072a3124635834f14d110c605d81710ad2) (q (ReplayFast.packedGroup 6 0x23224bbc6af0d6625da418c9292f32240a391c72300651d1e13a88ea8d43418c2a846678086010431894fe8c3f00f401f84e71b5e353c4c74459880a14240a996f0842b05e4bb4817c839f073cbb681231061073e97394ab091a1a8483186e70c7659142038065025a085422c845b0bd6237c0e786a6842b1234350869325ce418c373863b2c8a22e415993e70cc6196c33387470c3e37dc46f82151b121c9c39289c906ea39026c4d1070a62398230fc77f04aa090a159c6a10d264b9c831863b2bfa31fc1fd861f08c617fc12a82b29aff09f4ac58cce9ad716dcaf64d6983922c8a0cfc6e1033d28a61358a28812f030c04b4d51863e3bfc7eb8f5c9a8b16a48eb83090c95247e047891f0d31350e01e80431b9e3d248154d2d830e14d459c4b0d961a0b3a692ce591f323d32689c7431ea1342e29f92909a0714845924d018a4248c267ec1910d312146303885088bb1c0c2978cdb106e11cc37d93fd08b933e629f8e628fa714fc3e948518c5209bc6bf464d869e58543ef95e888eb189c3048275041e1ccc1a7847510a21932679cdf103023712677c061167933b6a5d936d21ae3a3a621c53f1885241e14a836323c11d4e3758753120d0cd6234833480fb01f40044ce782ee05ec05f818c97fb0d64bf9424d849a2ff23b1c7030c322362263c763098e464a203d081080d339663687c32cdd338e06e924899c345bc6674cdd8c8a5fb2161c2c327e5063e05c818e999f387c92f8ed2999704a4a438d5b01aa404480184bb148932fe1f88cdc919f081c4674cb5af7e406a658c61911350ace31d90630bfe416c1594ca78c32325e3a89732990b14f47ae47cd838209ac10587cc98e72a145068ad6831315140c4478b92c225fc4d2878b136d030606093be98df353c3a1909c959f18fcad68acf2fe91d8e3b1902098d727ec3c589f893631abc29e8525144d25e61a889b112f130d618b838096fb151cacd931522f52dee3098fad2a4608b2089c76302252dde31993e8883b10341ca949d083a0fd42318d9308b12da618f8ede96cf12dc2704b6186ce406a586c16f05a50cbe7df8135065e34c253dc3511e75293e2db911927e652fa0b5c62502d5283e65a92ea81e3061427086450a5a144c0528a0f16be2d543688535149e13cc72c81531bf218fc29a84870da2144c0b185571b3e20ac41480d11022415497d84af09e20ecc08b83f508c603c4c0080b91a663cfa279c535090e1b443a1873b276a20ac4148811100e415425788b50b0213cc07e8ac7200204c46b792bd1c79293e2968b550a26293c5ab8fc902d23972527d6b92785283e322852d014a061450785330a6a2dcc0e48eda941f061427086450a5a02945278a7b16e62b2c0e4886f26fa283a53dc6d10906144c78493b52d7e20ac09888072f4609745668b7b251a2c42527d79310d61fac93749df962a25544a98b6e913b0d94395c75b1f910f2eb2f8043079502960c2853b0a1e191405283650e5e1d6c2708f5d0aa25eac29685ed0e55143e05281850dae143c53a83650c321b5c3968d090d261a54b81853b0e6a224440385810c023e0c53b46018a2a48c22c0cf8314e5143e36b895512a62dbc2a087351122143c53e889d0e1a04c469e8b5a8a1f201c7c140a5961a02941b381850dae160428789df0a5a4d1442686010c32609c107834f16ee22444478f9714f5277e05281850dae277c28780a506ce061436b8b6f0a821cd4448888f1f2e293c9a2884d0c022ddc1a7820f14f70cb41438ca0949f061444ec5132461143e05281850a1e1b5c44e89df8c3229d49a2489d965a2dba287c185113a02942969345109a17942f586190a8e061436b8b770e6a22444478f97247604c4287869b0b52480c5be489d814a227429693450c322d6a44ec0a506ce023c0c2872f213a144c5aa84872db5160658681850dae40c444b876b0b7913961b390788483090481840a5830a13942c08a7d0dae40c4448880711261eccbcc8b61149e22742d285ab0b6229ec53c9347280a40a44ef834b01492276b098a728b0313940c2853b22f6223c7cb889116c25e6452786190e0629cc90a85a52462145453b973b113a29e43619029237a18d420297370b0203a491d806700d651cc098914496c3144c2968a7314ee120cb6d4b0d830a151c36b872f22f622444038f8114c2023c564c367213a29d62898a3a941b1aec9599218928f044c06f8c34830b251c0c28b690a7e45ec44a8769141a2d9c9078b52941b023c1b392f1213916f61a795e8830b29d4586894715922d9c1b3818518de28341b885bc959329d458689470e16321410783512f3222c4564887d11121af41b895dd1f7e1dac7bd838116c20c2424884fb1ff62d4c27093df0a46395a53ac9471d8a28340c28c72928f251c5b38c9714ea0d6c6538ac906160e043f0876518d5329e53a86bb194e42cc5064ca794ea3e84443876922ee05145b08c9f8a324ed264bca7516ce0d6c5868c9382021f845ed4c918c4e083c99595e8928f29d44a38b69030a28346488061161932461b2836f18dd251e189894709ca2c344a98b611a822d4a647d4011eee57a25b2c48516c714dc7c6418596c61d4430c8185161a5b44b998a74830b2d8c64786190ea218cc382823510e24f8c2f3831f18024b346b58fb51b922d4c5b0818502fe5afa5b1cb651922) (ReplayFast.packedGroup 6 0x10c020803d007e016407486690ea20c740df89bf123623bc22d88c11bce0a247458dbb1d261ad463c94f700be120425487430e7a29244c641bf8656016402b80e9063a1d4411d8055008600f413388a7129606340df907d114506fe01e803f037d099e019847301d303a46a1423b86de08ea0ebc2671d6e00cc021803d22fe229c142847303ae3a0c1628987130625945c18184858b016c75b80590b9614f4162899912a225bc8d989a883af00cc1428473008600f445381d70c2e0dd42984285808600f4453917f03ae3adc019805700aa016402d847f1a8614bc2998e831b420a140198465058a26644b78e6723090b16021804120b90a167418043008241744df41d780660154021803d00b645fc45381d708fe0a1427081bd1eb50a1602b8055007a00fc02c805b26c60f820ebc043007a229c8bf863f050a3adc382803308ca015c02a800d00b2016c23981d70e5247cc30c8f6f0b7e03ec6768365058a05d20ebc959131a26844a581d687c306346bd428580660a141f089650a4611b21f0c70b00ae21a40de83e0850b1c2c253803d00863a0c7ad88a70379099e13389a5050a276428c846d0b42173c47b828513b2099c4d2803308ca015402d847f13aa10ac302897f26ca1ae444284db104a4a6c27485a52f4a27122e7c267134a0a144ec803308ca1aec26d84e9138a16844ea8605109e25fa2d0c267050a00cc239853089d3010c02084e90b6e5d9a274c5190066119402089d520c65d4c4c988870a6a461a26dc267134a0a144ec85190066119402b8043008200f402c89b70c1648a444288251ab2258476c89d5236e271431d85cf0b410a1613389a50066119402180410022016c3d782850a5e258481583a912fe0fdc30c973306ea26dc66b839d23761ffc74e8f371326164483189c4850b003c02c872923e606c447b89b7034e3a22133c03304ce1524142847312c2136c4ec852d12fe3a0c67844db80660a14239896104ce14cc232897f2c12465a236c03300ae0f869b68e60850b0a144ea4267880a00cc02a805b1f9a11fcb2489931d063212019c03304ce11b4142c05500b20a141f0446d80aa010c020803d00b20a14667826b133a22f222dc8c1137e070448d432b8dca0db419543e184ea333a11dc3e104762192133c267007a010c299845a84cf099c0198057008600f46e786352f1e31a41fa840509b613a42a790d700ae016c23644e99db2015c01e803f12c22694357851f21ae2c4c43e90851b5213d226dc03d00865e3c202863518d215ac6e7887b0b4a3b6402c805b09b60dd43c58eb70b95136e02b805b13b2153c86b846d89d23972133c033007a010c2b585a504ce45ec36689771115099e01e80432f1e10142b58ed90c6a21ec397804100b2016c1ba85cb0cce168c366868d0e4e0d941334375ae66003c00891f30d8614bcacf4341a1721cd436b898686570a6c8a841bf861e5a1a019cdcf00661d5c074c05700aa016c3a1818d0a9e13a471e40339b9e23ac30c8751006606fc0748cdf12e64d12074c1bf0ea2015c02d84eb01d21864299804300820afcb0193450a5a18d413386cb0b462b92133c2672f3224fc494892f20d62492133c9211206244483588fe837f1d4402b805b09d603a43818533007a00fc02c88990ea606fc1928267213a0afc168816302ae139a133c36704ce23541338061125103a602a804306ca03a444c909d037e0d049548146837f010c01f869d09b503a62a8852d247100ce6e788eb0ea214cc02b8041007e01640df80e9064e0afc14d8c2700650afe133897f11aa240c151c6b527d5099e13386cd0e6a22444038d892f29099e15b892081d30d9430c853300ae0104007801100b2016c0479603268a0a541d485130a5a099c1928c3b05a203a40ab91d12a824a6410b96670b4a0a8c15f964f242a1eec4e289211f8e231215fc97f12de240c69588ac84cf023c299805500860dac2a886ab028e12048e8813104ce25fc5d2896684cf5afc7ca89a4837f373c47587510c321c0c2998043001a004401e805b0e4626b40479603268a0ea4289852d037e124cbc783f504ce0afc1ba866705260b8c16880e90022016c1d4800f00b24a642d288490d6635f490a89a4857f010c020800f007a0164236899c84cf1c0c1bb808f05c62d020dfc619268a14b42899603011e015c02d84eb0e0614cc0088059137603a40df83b7057e0c2419282e30cce120413386b3093e200c4058f7510ea45eca1b91d71389099e4bf896b128625bc49489670d620fdc133862b1ace0cac69d42bf808600fc9bc84db161906fe008805b07520104006800f007e01649ad82bf184e0dd431b81bf25321694495884992fe250c4b789291092259a4ddc619268a14b4b01805700aa010c020800b007a016402d818d06f20b144ce95bd02e526b6475805700b613ac3a88043008200fc02c832706ee26b461386eb09b526b647587511b9e00ce01989738a5a1542391c7510e45255689a86cd18b124ae90a893f2d9624823a9c00b002230dc3a948eb91d650f402c8055050a09d402b8055031a3862475c05700aa0034008805900b61d6c75b8da1137613ac4b989550a5e1884b018d93064e23ac07d83ad125525564aa801100b625cc1d48b83237a26b26cac1311749364e9a2800f00b21b0cac24d918d82223a6c4c313061e)))) (q (q (ReplayFast.packedGroup 6 0x66e005819a86eb002c827434180163ac219dc00b1c2d0cae00589628277002c09d40878016021a031c00b00c508160058204864f002c1cb431d80162fba162c00b08150afe005895c848f002c12342a98016254a14fc00b11b10a1600588be8507002cbb0426780162512121c00b053d08ee00595a0844f002c4a041fb801624f20ecc00b1269075e005893283ab002c11341bf801624b20dec00b124d06b6005891c82fb002c3da41798016245a0bac00b1229052e00589128293002c48640fb80162412074c00b1201036600588ec80e3002c473405f8016238202dc00b11bd016600588d280af002c7fe401f8016007a020c00b00e100fe005861b0e0a023c01f80410e861cec3fa891900b24adc95c80e308e6124c02b838d2141016600583610f69010630d86330e0a2ddc02092bf00b256dc353915680b3010495f805900b6455c05b8fae80b7010495f86330e9e1fd45bb87052a8a20dc0058295011e087410d8337003e036416840598016010414a808f0e0a240441b4041807e1cf495c803f0dc61384239873d0c36010402bc00b04360874a7e92b706c2055c09e8df502b61d5400f81d903fe0e9c0d940418bfa10ec702814f256d00fe1b0800b052a2b448a6803f223618cc371808f12261c14adf93a30d3e4be402095a90b4607eca4640558016081c92c8bef02f900fe005829515a218cc97c861b007e1e341a381d52b7e30c42fe95a91ad60b3c0fe827b08fa4fc4a54866a807f002c01f8295011e186c3198705067e05242ff83fd00821b847ed804381c6124a020c7050c66186c19f85ff07fa220414a8ad125f2002c30d95bf2b520b4416780d703fa007c13d847d035a01a4617403f8c664be483f861b0e0a0fec590894d06c21c1441b821b04865f541f3914d0c3600fc3708745180e22340ad90e4807f0a54047870522da35ac61840338c6617fa008c6271bc1003e30191b6801b307c2aa400b8016052c02f800d0a5e14b4020817500be002c0a5800d0a5a03a4397800f1252259c29b8907057d003e02f814b001a14bc296800f124a2e04497400f829600cc006852f20561864008805b0752002c02a800f00b20d9401f9733052a30ec7f29298807f017c0a5800d0a5e015c02d84eb001614b4020872f008600fc18782bf1a8214cc29d84d71301010648188ff17022442006c00b0296015c006801100b6075c07d80411192240c0bc88fb06ca0efc1d6835909d60cc20bcc1d7119219fc02f40418082017c005872f02f20ca41bb41798296003402b81d701f603a40bc81bd125105e600680570296075c07d80e902f223340dec36519cd05e6005805900ae052c0eb831d001a03ec008805b061605e41df83ad2e1505e6020800b00be1cbc1bb404181d2052c005805900ae075c18e9225008205e4466943d06163baa0bcc04102eb017c89590d3112e14fc7de4041829603a491281d70016017c46489030cfe23ea01ec62108e9002e074805700664db401e803f131e00cc0bc805f08ca14cc85c88950ed2002c28985588017017c0bc814b01d2015c019936d00161cbc2a88899001a075c07d817511423b64154400b80be18ac381803300ae0154020800d001600fc29681d701f605dc0ba834b114210cc2149505244e14cc2258ed90d521a6c85c897d0606223c10483091f2e0cec3a38ca9037d05e602b803326da06f40a580e9007a00fc4c7823b04ce14b40bc803300ae0034005803d007e03ec4b78d4d02ea126c2178ddc84cf017c29f803308ca26645198769231e25ba11dc05f03ae580c296896f12a22e044cc41bd8086010431d94fe829703a402f872f007a00fc3f48f1e81d303a4289814b0476075c0de41bf837e22ec13a893683af075c019423b829603a411d88cd028a237428a88d48477052c07482830476099c7b1892484cf03a4289805f0e5e3b64133423b850603a428983bf22a6015c019936d06ca003402c832701f625b20dec1bd04750a0e0748283037b05140de4283829603a411dced7127506fe13a826b1179052e02f80e90a261cbc0df814b0476099e3ad862100660154008805b23e6462c1d689d084773b640a5c1310476017c91d90d3112e06fc19480e90a2600cc02b8041007e01648158619064e052c392868d0d2a226405283030a4220c20a5c05f20ce003c02c81b10e5e00cc0a5866311c640a4a9d9436847703a42898033037e075e3949603268a197481541bf80be04c43e9834f2476324486989cd112e419c4df86672f32246a0bcc53300be00cc2328559104e15247ba834081d3017c29f805f006611942aa88271eea45ea02fc05f03ae00cc07489c50eb6052e02180410cc65d9a074c05f03ae00cc3ab875b0cc625fc007801100b2016c07489b7205246f40d89603075103a636785a918ae4dd44b0960311ed017e02f81d701d2015c02a8043001a002c01e803f1a86229c3a1814b031a139a074c05700aa06343a88043001a002c01e88a70296187a02fc70503ae00cc00780590656017c14a8361037e1c2c074865d0caa198c61d929906c2015c02a818d0066004402d94b30752109499b968102f206f419f8e3e837f017c11d832b0066015c02a805900b606340df847f1a860a0cb01874322de38520dfc05700aa063475b804100b21d4448d845b064a0c3c704405f84760cac75b803300ae) (q (ReplayFast.packedGroup 6 0x58141d984cd01fa2d4c2a384b489530a3c5ab953b14e60ca46079067111e3e5c25489311036043a254c6450a1d127635886cd093a1a2c2ef8b5d09021c0c5228d2f0dd62d645a985a91945103e1478b57011e54ec539428f86520a3c447840f09522d72207c32906a212e48338b5905d61614356808f14e60a2c36685de851f3e5c3b2828f15d62d72147c28f270629ca147c329081e2d64833828f111d12a6207906716b1103eba582eb8dd2303a147cf9720aa18749a2852d0a26043cb6d868924e909461ab820f16f5084eb49810f8112043c5cb4101870204043f0408984260d9c542808900c22c72109c10f172e084c1288b99051e2e543a88f6e851f043c5cb828f0c422d5413a8089163a083c1a78213280a2e44af58739092a559456b81a5150a1f94a0b8b40851f084c0878b97280a2e44396808f092a2a12128c10f172e084c0448b1d04a22e54640803d16a90946109810f172e50145c88089163a1864396953b011e2a12087c8b111121dac3578089163a043c0308a84821f022458e964715ae043c5c383510e160bac5cc870521660e0450d830906e23024aee42138426286c2d08b990a26022458e82510aae14ccaee8fb684a3144c1098a1b0b422e64128828f0d9e1b4c5c9908115ad0a3e2898089163a20a43b2828f172e20cc3b5882b100e16845cc8f81150a023c80d85bd172909460448b1d170e043c29e8557172e20ac4148811100e3e5c7c18a85011e406c5ca84b30cfa1b12109c213173218bc0448b1d0d9a40bc44b876b09f9084e0448b1d0426144c1288a85011e0d3c135938d15ae0a4c207901b172e0a3c3098c5a881f1b941358089163a0d3c38282350a262e5413e8957199e3acc5cb871f283a1d0475e88f91bd2060c7098c011ac9094604496d1163902260448a1b081e12a42be8a85062609447e48f8f1721094625482510afa2a140448a1b0ea258ec5cc4251972a022450d826f04a22e642be8a8506261ad41c287e50fc6201c7c19627170e2e4c371963084a31cbc2be8a8509520c4c128457d8afa2b5c2d18b990112286c135830f20e650e444b45a38112286c2be8ad7081e023c254901b0416304c5ca960316aa0c3c81c8b930dc218e477087e5070915f604784a9081e022450d826b0afa406cb10836d0d7a09f45b38ec28afb12a42078295011e2e642be94cf0b43144c7ca457d973212a40448a1b04d6103c36696bb112e1dac274c08f213a055c1c28309183912a65cb86130112286c105840f04d60d7445888890ed630a456b829b18b60dfc1898a8488fb496444f440f8112286c1b2802b172d0e2e8838e61259a375a044c40f29962b5c187838b172e11f45cc84a90d860efc9158513011112a65cc853f17221ac49f5425197322e5444e8251172111f623e8ec506b22a1223ec40f29962b5c23e8c43173111f620794cb15ae0dbc7628a8506162da2207c34b06ca0d845cb8a850d76184c20788af172641a45cc810f28c62e1a207c365172e0d84542834b15ae22c4444876b1f710e2ea658c7329962b5c369810f170e0a547628b9909522e4430588b106ba220c32496991941043e08784e71731043e357810f07162a1442e8f828717129c2748b99081e0e2c58e847d06e200ac50d447d86a2103c25384e9173218cc3578f650a6613844d88a271e1638f45aa851302ca3c0a1c5c70b007e1384298910706ba0d8478d410f8d5e2b5c18797d1163a043c51c8a1a821f2b5c08184a706de283c56b8103094e1c14270838b0a7a3cb47758dcd011e1cec087440f8e162e54207857d0dda16845cc440f894e103c2748b98881f286c357870b172a25e458e863f26090e361ad97cb1f050e2e18f8eea81132d54366853f066a45ec5ca8891112a225c30c88070ed21dac31a8559070a1194134866f0b4a393c379808917210bae5cb86af0d9a0bac50d838b08fa2c721c5cb9706c2532c56b835d18850baeb7f8b9681131b0c30c80890b6e170c5c986b5150a5ccc3a88b990c560e2c1db89d7071a0bac1b1840e85d71ad454286c30e5a0bac207c40f16390bae14a80070fea0b3c61d815705d60d0a1c5c0890b6e2e4c30c86b5150a5ccc3a88b990c5616945aa81a50c2a103c58e8d090a260e2c56b830f1a5641c450d889719621dac1fa83850702088cb7540898c32168c361972920521ad454280891726599c2c2869d0dd230549bf8363238a32c412482e91ee5022635a8a850ea22e6481481a50d865ca430c8b550c5602242078b1d1a12144c1c5440f8cfa19dc1a793908717185433c8677013a286c29f87351a16082c37e826b1126103cbb14089973218ac35a8a850cfa19dc56b8c15061e1f3450d8cb1257602241c5813d0475168eb9986b5150912ce5c386d10a7a57fc2d285ab0afa2e4ca468ad7076612ca2d0c75d10dd15f62d285ab268e2e4a274cb8709cf3644ab444a995ae1b64309835d0952136e35795f68953189c3158b9517265b749068e4c88fb2e5c29f847d0c1a21f47bf888f1f2e2baa23ec351172d11b613e8cce839f0f3c0e7445b8be617b405e86a6889709bc6674433a336474c7c1442f86ca410a005c00b123d10a60058762884b002c616440980161022205c00b12450ff6005901287cf002c2be43e18016408a1d6c00b1e710e9e0058df4872f002c7a342458016091213cc00b04f1) (ReplayFast.packedGroup 6 0xb2e0188645022613841478e2729765fb413a8eaa852f0c3c77e941d1dd50a3e0898b5309c20a3c56395b727963f4c165428f8226093401886450eba2d4c270853d04ea0a0c0478319051e5fb495e80f106ce3b449a28c6f27fe5ec2147ce59283a38f2141d0af0cc23862126c0310c8a09d4667827d10de2b1cafa830f271a4ea458541138226282ca31854f161657746054113852e12240188113049a0a5c35482350c5209bc2a7828f0132043c29c810f0a9e1b8c018864505060b8458581351bc64d346f642e186ca052a14bd4950a9e08d4018800316b240e4563836d0d7a2c2cb688a72851f00c432286930d5a023c361800314e62d5ca1f8b59062654ac92642838a9e0a0c13e8e1c85073e640a981511faa1cb2126d17f1cd200c2089d17f006209bc11a86450eba52542a7863f022507ee05e89848227044c0fd925f2e56411408741fb9c3a354c29c8e19021e51fc24491df2de1044e94b934b21ae09342758d5c806307ec018811314162d6c1418a73051e21c4b688b0a851f1d445ae843121650a0e0fd811314162d6c147875105050a3e0898a0b16b62524141c02b16b900c65ad81fb0226282c56380310ea22d743578b3e806300c45ac8ac70dba044c50581fb0c5a2d6c8bf8b5302060a0c585828f052e2d7430c901f14e60a2418587cc852f45fc3858297067227241c542979b964b3471d428f80622d6c0fd917f16a60a0c5858ac702062d640898a0b03820d2c1478b5d06b629cc4a381db1b790a3e30c901f1f920a3c5ab42838226282c56381fb00622d645ad832905c20dcc1a583512a7e2d720fdc0310226282c5af81fb16b218b436a84db16b9084e1b082be83f7044c5058b5f03f658ec53941fb8226282c5af803116b2419c44b876b112640540ee8b0b0c5a023c1b1829503f606141359289158e075c274834683f7129c052411385062d740fd8a7302262d6c1098b5f0ea2103c563830b052d0a0e0fd8a7302262d4c1418ac705bf0b7c36087c8850707ec53986bb06b600c45ac811316a61b6c1418b5f0c56077458596b1021e15043098674850707ec539835b0e16044c5a983710b0221b43b292e90483144c870910683f707ec1418b0b03ba2d7c8d1828316160e341208b5c871b07ec0478113071a2d6a207c75110dd0e360528b5f0a5a5c420fdc1fb0507084c7628b5e8427044c0188b59014a0a0c5ae41fb82262c2c0fd8b5f042602945ae41fb811e2d6c0fd8b6116b907ee08981fa84835f4456341fb8e162d4c08791070a6214d427082408227044c5ad81fb161607745af8ca716ba0d44be88ac70d7a24c4aee8481021e441c2998d3110fa4ba2141c6af0c561b3cafb41fb96b6044c7628b5f00622d643158217052a1b3c0fd86eb158e0c3c8388891111e201c3b291d716ae185c44d88b107ea2d741b18cad068e144c09885010a7e485c08741fb82263b145af803116b218ac14a808f0fea1c44246848b021e43544488807042e00c45ac8b5b06c24744a658141158e0a0c18791d716ad044e0898b5f03f6518c58541fb82262d7c5ad8a73069a45fc3a88c9316b9044e5398b5b00622d640898ac7141a2d7430c86b52856419c2d4889116ae1b0c1ac951e822700c45ac81dd06262c2c83394cb112e0d2cb51403196b6044c0188b5f03ba2c2c0fd8a0b115e00c45af8ac714e60bae1ac8c4283f700c45af86cd03f629ccb5d8891100e5a64bf5403183f629cc01882998ea245fa018c31316ba0d6cb6e803116ad0a3e5398ac7061a2d4c1478297863e5b3a147c751071a2d720fdc1fb16be29cc147829716ae0c4c7c78a0b115e103c41a8b0a852f16dc30b8d6b291a4fccae1428f83f62d7c3708b5314e62b1c1ac82df0f921d943e088b100ba2d74ba58b5683f72d4c05284e716b9044e5ad811316ba07ec147850f16bd0a3e0898ca716b907ee0898b5d0c3207ec64b8b5e83f71b9c0898b5d0c32023c0ee8b0b052a1fd41b18d090e2212040fd85131b2a043a089c28f1616044c113c1dd16bd044e1478b0b011e044c373858516ae1c2c17586a905320a4c14b8ac712f6144c883854b044d0bae38588c70e2212040879107026a5f9c29c938e851f023c08986e70b0a2d5c38586310e120a54388810f051e2d7c883853909621194a31854f16ee073c611428f8dce023c14a8711021e182c366854506c21cd4b4c886082272d4c08984e716bd044e04786e1051e13843838b530d5e14f408991a32166282a089cb53158e044c08181939b9a064c6e9428f96a6043c2a1828f16be150c6c8908c851f043c5a9870b09c2441c29882419eae13cc7ad41dd8652303c12081dd0b4a12745ac934705d6282c5ae8b9b0c0a182c147449d848207742d485ab051f2d5c1478b5a85d709040ee85a525ce0292120c6cd0652303c44890672d7650045ac8a0b05d60d44840850f16b90776120828f16ae12745ae83510c1607745cd8a0a893b201c36697eb14e609041478b570652303c149860f06ce3282120c6cd04822d6a207c5a50b524d1c5ac42eb8652303c3ea88910d2e419c5ac81d320c6151c5a941dd8652303c1478b572a7629cc14986b10d9a103c40386f3061212745ae81dd0426192c17596050e0e24c407c89ae893b0a3c5ab86b10d9a201c379830910220ca4607953b14e6127434482930e0612a45ac8d2f1ece))) (q (ReplayFast.packedGroup 6 0x1be51985152395002609f84d52bba002456180a316621b7c037820d0206499c592420d801204fc68140a3801208347348009027e135403795dd158610345a6830f164a108429085311e025e4472f406f8012135409f853d166214e459d806f0842061a037c0091cd20832004c20d0ea200240378def08d20024106875100de138426a95dd081a107429e8c7f02223e6455c830f0bea389c051919108fd107600484e1041a002403784f52daa107227ac00900de1074290852d1e95107629e8b1a80df0024106875109aa57740378ac1165e1b4c0818b230a42499a037c40d09aa08343a8800908d213846924009841a1d44b7c8d69041a13543a8840d0c821b8c38296f90b425774324851707ee181c2348559105a20a43fe90552f8a107442084f109ea02342018ab7090204c400485f3061e002c7cc806f1c55192629c85a18ea216822f9cab7061e394cbc88ef68b43072408744d58a9e083409f84d50a6615342d08b311676177e28b85de8b431d4459791c9167113562a68645041a07243ae80890422153c58d413fa4d6221c3b485a12bba149409f855724d6220c403853915765e4c087413f827e192438585a108433e9410687051f4605742068b010dc61d2c142972b0c2e197421084d50c0a165c68a45a18a9e04fe2f985a124d622243b5854d2bba04fc55c45f38be616849358883100e1abcaee92a7157117ce2d08b290a6617ca324c70b0eba0832302c4892e46002a2f9d24716350836302820d10de17cc3248ac3061e129ca5d925724b23bfa324cac3020618ee2538e5d232636e22f9c20d10de187c32485330be61ca48f9831f094e138431d86671b3a3bfa333c31f0a2e0c3c77d463b95762adc9708abc8be7129c27085f3063e3f022f9d7331292187431d821108d217cc087463b967218ec3ce4649841a129c43784e11db635447ae89491a5918ee1fb8543090e144c62284f08c3f14b456746058b4208368bf820c8be7326c55d8b392bc22cd2106c5f310de2cc455c8b1b09c208341b397b914c908367e48b2b2d522cbc7b7901b0a5a1a341068b288be745fc357886f157249ac4418807254d177eb4f919a8b4349ac44387690a4a5fda159c2b313fa1b442d08a090a76177c4ee91b91f05177e2d08a09081e27ec90f84e5140d168620785a10bbe18141b986e50be6281c3a893ac8be70acc4fe853d0be5181615989fd0a7a3cc43a88a070be70d74a8e89fa8bbf0acc27045d38a9a39622d0c2b313fa14f42078a0504fa09d4270854d1da1103e4ff85a1056627f44ff840f13ba173eb5c8f828afb14642e9440f856627f44ff857d011e0acc4fe83672c0627e41088a052036103c50445a3a04a45ea159c2b31412168c50385cf140a0b842ef96f7039227ea2efc5a3140e0acc50485cf140a277424a8a0106b20c4c35a82750dc655cc50186392f9a1694ad386f68b9f0acc50486e30b46281c2a7940685670acc7d289ff081f103c4fd42b38566168c50384a70b9e18ac50196232dba22e42d28a0113fe14dc2978c6a8b9f168c50386cd0a5e14b44fd89f9209a27fa159ca05056616ac4fd853f12a90ace50284a71406588c45c85a513fe14dc4aa89fa800718e438286e70a9e0f3c0e784070006439c1598c228b47168c2e189fe8b47168c504870b0bbe173c4fd45dfa4d653844fc45cf89121c144418889100e1dacbc989e9071a27742cb8bda8b8746b44438769193d168e36685a313fe3e6c4fd45a38b46223c3b2923f13f5168e45c90671405168628a89fa85c3191417045819d5a148c43f457d940e546c4fd45478a66101c6694541821e466c5c7450f85ce2d0227ed2c109ea0fdc0ee44f38ca235541be8d5689df1db427a44eb88d214e42ac8819115113a629c8850899b2a2c5ce953b164512e693284f8896b11dc02044b38806007a258c8431ee2566206cc29b0e420c0c0cb80d8895314542908a76893b0adc57a443b8e064d145228f690a265b12207c515076b1b345b2438d8dd629121bad25f0cc23bea178c2f10673191443782e085e3077432282f106e20ce4a5d97ed04ea497c761433986e20ce413a8e1486730dc432287971c790bc619c864504ea09f41788e151fbe386429c84e12f5e043a178c27d0dca14bcb0186210e0619841c6834b0e3a05440b283b50d4a55f439f8c0105e225a408f84cb078a4db41ba43b58e860e0ca8287df021e14e4277832f0626298a1c6c6e50a5e580c31087032456501434a800507160c043a08e4707f617fa1c5d011023e339c0c6814f26da01a43c743398a5e580c322862106ca55b41b6842f2a1e09d413e85fd1c2a19840a78d830ada10ea170c27508d90b2e3f186c32a3d0a5e0ee86450e5e1d6c31096030a5e4d8c8f9847514c6125458f42278a5e11d20eec0310c8a09340ee8a0b04de09f43ad8cce83bb0b2c4488807044e2b1c0ee829716ba09340188645076a22745ab41dd849a2d7c0ee8b0a859700c41268b5f0c4e41c45638227844e0b2c5854227849a089a165c2972ada2d7214bc031052e29cc1ad824d1a6e2d7a14bc24d16be0774585870b0062191414b8ac706c2532c505826f0eb211b214bc24d16be00c4147cd912a3109361478113049a2d4c01884e10c8a14f414b8ac705960c4c53982e1283a0dc4505826f01ee3b42170c08f0dca1c147fd89691c79) (q (ReplayFast.packedGroup 6 0x24400080a101762d4428e8b4f0b6231d205dc0910142125424285610dfe2fb428e927f18ea16a44418be9083622bc58340918002020453880910176188411040bb956202845598ead11121dac1ae95e88123279c0008a7115620284040826d012258fc55940918a2a18a42b88cd7207e16942d38aad25ce160454b40018102028400085150c99022e3ef85bc800315c466b840d1562300c4e989cf0c1e584441a87d1041e0d3414584850ac21bfc13882730176265c40f839b07321f143df80910f663efc3b880ed1fc644ac1998139041a04dc3be87a70116000205dc27304e2183c188938301221f5c1cd94cc814315c427680a101762c9c54783550c160a2c35f813523d902ee547808101762b7c2768063175a0d7c0d386bf19c902ee2768063175a02ec5d581950b4e2e9c4579525144506565d6835f034e1afc0ca40bb89da018c5d6835f034e1afc05d85a5032b555c3f988831f5902ee2768063175a0d7c0d387090d7e341c41b826904122dea050c3211759022e0e3819481030bc414b86bf0ae2020405080bb12be256c58c860f034e0a2c1a9820f0b660d8c8ad915d03e20244076808b05710d8e1a9828b034e121435f87b10f8626f437782b48123083c1a981a70c1e1dcc3be80912a7208ca0e3c58f038d024610680908273083c1a9828b034e183c35f85e1132a04e4048420d86a601d41fc820c817715c404080bb01410206040829706c62e141b28b5f056e0c4c56a94cb1f1e285a1b1c29706b2069c5af82f10b4a1afc2b8851d24fe221444187b30f8631046368ad5268e59da040c2f10b4a0a5c35f84ed0176018c5d681a706be147c93f888511061ecc3e1953718da288c0408ade81770a5c0d380ba866b150c53542f1852e0bc40ee8335175a147c63a433585e215c4276832180c60282178c539052e145497291cb10790b2ea6b8ab2852f2a3c54084850ae2146c27692e118c633642d292e72145093624a8bd6841b1214107828b0bc20ccc3eb87d9222a20847c5849b09ed05de29c853d0d0904ee2348a8080c704ec14a8363011e0224031861920361cb428981770a72083412682970a82108214bc6ab0dd61204b1e814a849b0d8c047901b0a7218643968513120e04c420e420d811204ec0318363011e186439685132d3d05de0448177033f20845194177811204ec1b18063011e406c30c872d0a2605dc24386810a8a580c0ee84fd02624744483821703ae3e2450c4177aee20f0a031c06302760d8c0448177175616e450f827d04d614e46679603049a145c0cf96211c3a3b54a5d816308f9067e3a18a4129a1062675987431d7905de031813b052a0d8c044872f2a421b348bd83ab111e2e7482a85610c1e21842d48ba32c0607741fb8f87143e085c8e8813109f212e424086e70fe904ee031819f02762eac54595210d9a0c4c35a917b11221f0c403889d0de62e742d483592c762e8c02e8a1f115e2b6a09dc619033e0224381836502ee085c65894cb07ea39f40c48a8f06b214e41c087e1106e04ec82a81dd026233220c4c36502ee1b340448cb1042e1864381853707ea20dc09d81dd0262145c90b4177833e02240bb8a2313c214dc5fe4177841a0d940cf808902ee2a3c1ac826b062614e41bf8f8f0fc61f845d0880720aa1b0c1df8f832456144c5c781dd21d212043554177841a1864b1d80890a6e4b5444b876b14661e6c447862f05360d9437f86cd0ade09ac10581bb070a0c2414b868d0d860c0c54380fd202215843078189064204c4a93852f071605da14bd22b0e5a07742898f88841b0d940cf8089041a2a3c4f08a510a6e1b342b781bb03822a249f586ad027e48acb33420d841a288c17589ea841b0834b1d8ade841b39f430c963b06b23e3c92d82cb1741067e0318365033e1d44b9c8e7d063e27d424b89e104d6333cbd08e2c833f2a2c1ac83650626067c1b794cb16d1067e545831306b20d9450f827d04d63a8c9938fd31c25018e044820d052e018c2dc833507ee145c234819f0bda18748e88c8d1439067e206853910a2084450e8a190dc60752031c36500c609d4322827d052e083423f808905e21b0c1df922b049a11a40cf8c21063e39f429c8eae833f1874361827d0e861cfc15095811b4e567c8ce83890c7a067c18f8e7d2b0a3aa40338d3285e309d4322827d150e28741ac83130c52082c751831f05e25884299822480c70a5c031808888ff0d944fa82e0852f08343228297113a2e84543963b28c22874ab68ad8852f083414b80888843580c5af441dac0613f21e1d60303b90a5e32283ab17420a5c1fb83c317121b3413a860919d21694973943e8787189c1e18aff0262144c38643ab86c61caa106c20d0ae219141d5875b092a09d46bf8ccf151e171c1b18295195a027494995a902ae3a5c58643ab81120eac031c06306ca0fdc2348517211256d4299813109dd018e320824d0c420d940318ad0875709d4322827d075618a4105841d05e20cd41b286b1063e39f4751835914a216c4abd441d8c06158437f83f7108e5e2a1d5c2750b6212544f0808f06c60a5419a851707ee084464a8a1910a61b8c463814b20aa309219ad60304990c8e28b833484430fec45d420d81121ac414b85450b62180c2b08627226a224c88a8825134e15dc1108322827f1acc35a86b1150d028e1d595a523f5) (ReplayFast.packedGroup 6 0x1ce13a8a2880e314bc07840518d6a31b2027c6b11d8d0136440807c809317ec22d40478dfe175a017c05b005d00ee5f2800117b100d634682fe8053042c088848d01be231a010c44f03f5006e7908e3b2922008400d92768043008471d89c104e2333a010c03b005200d478c801b1b9600846cd80cf022e00dc3ba83d7190e3c5a01dc7a31c7500a671d80211b3600ec791849b00523c5201dc12d006a3c6400d8dcb0042366c08b8025006e054c0b38df31a7e06040bf80b31e4a35b478794b121ae4af478b8ccf1dd20f5c0f78047201e01c47408793094e01240824035a6de38ea010ce3b029a37cc00d8dcb02fe35b40c78e3a803738ec790936f009e131478b8f1907ae008401d84a7023e333481084c71ab6023c6cd8025261e333c05a95ef1e2a0ee43f786611dd2006c08d80508043363c0108df3009a3c940c194911ad9008601081531e45008669f80730a2605ec0398d9b009e042408f80211ada3c3ca6182f5261e3ba474d8ccf1a8e046c11b933b006901ce6668cca809f047c08687831be6013479280e12b2202e46868d9708b2334a026ce3b009a3ba40278df31e42130420894551b36046ca588f17007651d478c801b00e2363c69f401b9dd207940f781f303d63a6c7608f2700363a02038c1ed1ac23c52025d4870096356a027d4711e41013671d8f0f29764c82025c38d2021012616c82db1b163a6a023cd9b034a3ba489f83051311006e0cb804700363ba48048f0e808f06440fe8ccd01aa035c06d93810496092421a401b8612004c00d833b27e501161c383d5073d00e63228c7e804f311c0138cb7198200a609695ee804f33040138cbd07de52b462340278aca158401383db074210545fd80291836371c24d8cc502ce311a014c0270aca15840948bf5198e0f741d09433197a10542098bfb02da3312013cc4719821fc43d480390fba1fb40148027185600dc02285670aca3be405480c5017202fc0288c89181a2fec02681ef03d201cc63d8c9918ca1d7c16180cf183500e60138c2b0ac60f6c1ee83d5198232f46638cbb025a031c65f83e70e3631ec64c8eef18c9009e01c804b0072311c0138cb70ac64b3425380470fee15fc65d84c51981011e01c8c4719c630e40688027196e00a42b385650f3e330426280491976126c01d8cc50ec201d40b38bfa804f311c0388c390072356c60d802719122fc408f92cd2492006c00c8013009e331c03b804719320cec3d081b50f120332027c039259a356c60d8025004e32240278cbd016a07c40698cc0808f004c00c801b18362fc403b8c99067607bc02381b518c90336a2d8c6480ef1234484802d057a1b9ca5440718072338c623404f807233046238ce307d240846ad801b29660ea4215817a8097356c60d4027988e01dc64c803919820fac10280710232331c58181fd18f631948c980270ac6158402780d300961fe203bc791007300e466040478ace158415781a88073048c01c804718f60bb464c80cd03e612eca4f8cc6808f00e45f881e503c2079c0238c9918ca331c37584bb098a0b941f984a2808f07940f38c992942331a01ccc4705b2159c2b1819518f607143d587ef0aca00e425384c5078232ea01cc2d90ace158c0ca8c7b038a1e943c28039008e306c01281230aca1e0c61c80d10ec201d45fd8167198a01dc24d949b196d065617a8cb2823307dc03840d3898a32ec01d8045009e0f64a5a40cd97e207940f981eb18f6331c63282f305f633f203bc0452669013e2b28563094e131465d83d9077901360f181e71912081466340498aca15841d1850b07a632ec2629350808f2fc46654045988e01340228ce31856045c0a68c1a808b01340228c990236046460d8d5b1855011661c80451836045c6158cc1009a2fc4023808f098d011e026831e808b01340248047008a159c2b2816302be33145fd80751ab630ac0698cc10ebe1de4a408461196d013666082d9008e011402685670aca158c0278c2b022e306c0668c7b038a1e940a68076819b013c615811919320b9c65940779872034c3b0807502be2fea027c2d9008e011402685670aca158c0ca8c0d009e033406e80d51872306c03b811b0ec232643d282ed038a31ea027c2d9009e013408a8bf10ace15942b193df267a400c25384bb197629141de87f90f5207140e34195809e013408a8bf10aca158c05c81c327be4cf480184a7097632ec52283bd0ff21ea40ca81c798f60bb464c90110236306a0e1c04f009a04542b385650ac6006c0848d0d01aa08d460d811b19320bb41778c7b03861eac3f783bb19760f9446788d0832b159c2b181c3038a08d416c80a7002640820a3cbf306e504e62d294be826f168c45840ed8fea29141bb40e78c4a4eba050d24510b1020628b84ea80f30e54250400189da15c4040800108e618d41fd80a10a2a186c07387030a5e117441b8cdb13564ff4252978f028e115c03c82550cde1a841f685cb297638fa073c4ed0ae2020400080e70142145429c9309090a03b409a92c11042221c165828b09c503b68658b5081cf11cc1fd861b0e12226c41b980f0aa2039c590814713561d5a073c709106e087410d80fb08e6186c9fe83c909a242845e7801f02da056c07340bb88e618d430d82812299000600080918eb635fa000c0bb000258fc04040018122000424a8b4e8177))))) (q (q (q (ReplayFast.packedGroup 6 0x3460438afd012e2bec0648abd06ca4222064c0610b7a295c3f396030ed22b6456684690a42157204bc08715fa3b6c322859c810f025c0648087157a32045668621044d032604b8ad92c062b346408abd182e0aa457640c38eb6006a060c8b915ed021e04388970ed602f652b8313015709d41ac837e810f021c04bc06d15f5021e154904915d901b60438abd012e2bb40a2806d1f462b8c56c853b0dae484204bc5190a6e021c55e872f0e6e223c417876502624aec7d08a56810f025c566806d010d025eb498aed0a7e592476e8ae2810f468443e83570c1901b635c8ad8806b1b8438283711ece074c9a39563015600d4afe86a52989015e18995a71f0500b60168e5c80ab045c012402d805a0a5400e86731d92023c3848bf505a2528425f84c3240100b6016829503863974094805502ae0d1ca3e868680ab397400e8295011e1c247f584bf0845012614a9083011e1c241a183470f1a099c2fe80d10e8a1a62016c295005a2b44438829505a2070cadf8324805b0a5416a802d068e085c0608172805b0a5416a82d103860074047802d200a5574adf827b1efa01a49d283250ca6075cac18e5c805b397414a82d1005a1c2404782d7097e56ec6b1402d852a0b4475395bb05ae358a00ec2950e12078402b801d005a4f8c02480550192070c08e86a3068e091428084270a610156024802d003a015c0f0829500aa427c1a382450036333c0ad82291a4501560168049003a015c0f083f11ce20a54122801b199e08a469180c302b600dc8f04049818e4db47e981e2805b007402b802d0eae0aa42a8402d809219743348057005a227ca4384f30e12111405e889b00f900b6024865d0caa007402b81e1052a00b4a4382450e12055c1a181fb131d00b600e87570092015c32e8669011e1c24272922b13e605cc5d88cd3005a56dc02a807d042e1dfa02acd571a4208a4328402d803a1d5c02482950e12023c91589f302e60b5423c831b03fe1974331801d052a1c24016803704360fa494c40498cba198c32a801d052a023c3ab872d02c612c4168401d803a0124036873d028a0152036d4fd00930074372829500921cf493e806d029a2032036c01d00921cf401f808f203614c48838e3e809301240f08e5c80ab00743728049052a18cc01f8709068e17b408e909f0b7e0fc473895b7063a05ca024c01d0dca0a5440680f926d90076384808f052a1a6400e8175091e424413380870cba141c019401d8e12023c14a869900ae01242f686170cba0d1ca8780e50926007402a81b31875015614a81e101ae3972024c057011e1c240248055024226ba02ac049011e406c01f85310e1218cc8838f7100aa1d2c0fd8d5e80ab0124047901b007e14c47b8910708f211dc22180370066087408e809700aa1d0c71f40558c66015433640498e12023c14a8699007e406c02b889f01b6124c1c8838f00662b44024948729da441c298806d0686353c2f1406d867e053471f405783c20a54047806d203600fc463894f0dc614c4074814b2a1e033402b889f1ab6036401984410a9e135a06cc295011e01b4463803f0dc6052c4a780e92a1e033480d853115a2015c44f814d032a19747384057ab6e07fc8c8925900ae23f2066c295011e0b3c42f819680db11e4036829501b205b409380cd059e30ecad482072ed5033606c816d024e078414a80cd068e01b488781e7200a0dec4658295011e0ba462f8261038612d20b6c295019a0d1c0368709071a068c25a81ab02d9068e384838d052a0d1c802850f032f068c0b6c14101f5049e38480cd0cae0a541a3900500da0784465837b221e17fc0f3816d038a065c61d40d98e12033414a834700da00b6562875708ee01040e2802d068206ac21440cd811e075c10b837b043a086c93e813d003e01b404781d7221e0a5407d85fd0bda078438483e3011e049c34f839308f2010406c80cd28960b3a093c3c909ad035e0a68127116500b606b802d024f07fc168411d852a03240e1868681b301040d780cd080501b614a808f00da03a4373821d0436075c10b812700ca01ac06c927d03c620046d8909f295204f425940d980da085c04781d706f501b6093806500da0a540478709200a0d1c0f4811d038e0dec01b86eb0a1e036432986572e623fe20e3c29500da019408e81c703d20dec802411d852a0d1c80295bb023a227a0f4c295024e01ac0f08709299630ec0cb80f90c6e0b4409081e704c2195c21c844309ad079e226844909ad065ea6590050492065c7e897310365049e14a81e3024e0b54095806500da00dc32e86630cd21954384847325ce3f444f9817303ce0cfc70a8e2f0452345a0f3c709200a1dfc62841e58e120a7c10e801e83c703e444f41e1852a157ca1a82d0838f00dc61341c583f207d416741c384062b9a0dac2d105aa07fca5241a983fa4a3a0cac0c9277d00de18c831b0081009601b80250f71064618f8f04831f1b3429084852f4e5dc20bdc219010a096c131416d8bca3bd208dcd81284904668ef971700d2346a086ccf31dcd042616682d505265292019c7050065041612c944e82030e54078c4652141038637488450959037e375814a81ab09f467040d386d2165c00d40d189f60162067c24f04f90336239885a81674e5c42d86728153023c1718f6880fb18d43534077869a040203ac7070c09) (q (ReplayFast.packedGroup 6 0x7260bc806d2a32223c7cb912b28c202743978b43147a2a9cb4192bb179604c469e8b9e82f302740e486450eba0b8400d823506ba0d3c5a194cb147902760e4872f0c8a02741a780c2813b07a40bc9603013a2c420bcc1e902f21c0c13a8627013a2c7cbc58cf510a62cac82a8931071a2cd42409770813b05e40f4872f0c8a02740f541e982f21cbc32281e92ada07ae3ad82e083d329a40e9c359191d05e613a86090c4e1cbc322806d28c2546436c889319d22094816817914d25e2cb1f8a7882f31694b01846902f107261a58c8e838f31542cc9666836f1b9c62a41758b4a16a42f740e78a2a488a056c063164d0166189805902e902ae2a7840680b302ac02c8645015a0a947a0925f2d161e5c0db8da50cbe1d0c7158539038e14b4073810e838f0a94b4594051c020854051855328ba53220dbd25f2d161e5c708417580b21914152827501c70a0c71390d91d5502ae02c8313015606dc7c140ab81c60aa41898059015a1ad405540e38626016405686b502ea02ae03082750c1202ac07186e1140502ae35a82a500c209d430484950156038c59587e31406201c31c97cd0b4a1bda0bac1c70da61a041898059015a1384152836502ea48ac29786c300c6028c28a83751cad05d61b28645054a061423481c901462b841ac8275077e10bc0a98174839314e428b876d2199071e18980591f0206de43b876b0155016605682a500b21984b4581b70392397472b87510a2a071a0e4c0ad00b20a9433081b72d1639743a880610392028c1df8b3883931d440c385d2836f0a94b4581c91cb9016605681b700b207263a881c70a5a072202cc0ad036e1d440e382a50626074c28a852106b201844ef81e924be3b8c1b2815100b21534aa941e986b2389c71084e106ca5c8402c41d386ea38a20e3c06103122c8a0dbc3131c5a497c77f40e78c8a072477f925f1e821e5c7384035806a5772071c6cf01cd02b61ac80ad054a0d94071925f0626198477140e3854a0c4c0e38e20815b0c4c05681b719de14b4030835901c65b0a0e3d68b1c69038e1ac83130f86201c0718f810dee0e5434185a5103e3d120dbc313054a00040d38b27168a1454b5e41a7869a04d465740e3854a1fcc4038f8b1f022d1436586cf1406034636191f3149e1d6a056c31306b214fcbf740a381c6028c59a80ad167a0c4c0e386190ea218cc04b81a71cf65a2c74340ad86261b3400c963b26e24dd42078a030b4a4d1c5ff881f0f865b0a051c0a300c602b418986cd2c765e54517886b2ada3dd429f884b15d902b60518063027e069c1ac83130d9a5e54439886d222a1f047c582bb093628ea051c0a3015a2f34189824d06b2069c9b88bd3039606e41b28e750cc2380a056c6e506da5ce414d8365085e55b4a8782a1028204f4609827d1b5602b4a14953d01a20f2c18340d19762041c5f140ad9b06404415540a383d207ac1b280a30e86074a051c31f1b3a388c1b28f130e7e1cec15081b72a7e0c7ca5d97ed03da56d4568821701a2054c0a0813d015a1aa412f844d08aa394402d801f1f0a028c1c941ed9b3a0c7c6098ea483d307a46ce831f06ca08fa0f5c49d064107a6299853d1b3a0c7c1ac81e929760d940dc8e75034e2f345768baf0d6a422465a8a2f00062f242ca8bc683d30d641b28e2081c754ec07141e7946e583c74f40e38652038a0f1cb150cfe29f20f0cf5b1a523d0a0e9c3590035038e0718a98838f299c59a8495167102ceb6c83b129ea02ca0e2c27d1826333a0e1c40f032f09f422540e78b56039a0cac34b2a6100f6640803d01490626154806282f3029497386f881c7018459a405980c22ce200cc35918cd004e00c801301c601620bace332186384a0b6c6d1090e177419a4129851a121c2a181352f021e647d34127861e297a090c3f1018e0102039c073199d047677387431dbd045e00482b281cb0d7479740db86262a7a06cc30f15c1035e1b0814d01910346320902681930a5440640c189760e3205ec2e71ae5011e28a86b30d9a14dc02384851a820a1c8a4830905a2200cb0d4097a73245e43364087a7f22bc4453404d8c860132036c08715f201b457d809715c602f414c8afc817b01b457d80bd0a5e2b3456c852d17022bb205ec08715f214fc0368afb0c324d145fe8a5680db032405e8aed00da2af404b8ae30d5e0d447d6806110fa295c7df9641115501b60368aed017b14e48658ad880db030404b8ae3091201b457e86e30fea02f2060c70b012e2b8c0438af915b21edc43e8f7501a2030457e40d1891218cc371854b279e423c3648711067a05e2060c09715c614fc85c80c0819301b457e40bd86b6295a04bcad90a7a025cbfd8afa812f021c57c80bd15fa1d4430c84a72e66138404b40bd8da2021c57c861915b228ec5be851306264d1452b4097a3ee295a043c08715c602f40684087812e021c2a78afc817b025c0438afd01b22b640648acd010e2bf406b86e10c72025c29992030fc6580c05e40c9812e021c57e80c9157a0aa4576821101b3153c57140d181a22bea06bcaf70c4a19142e285ab0d9e03640438afd0c8a1d7406b90470192215455e88070b725fac52b40d9a3623d7a068c58115b1025e0438afd1db6025c57d80d101af27c41378629010e2bf4322827d0416032455e82a906ca2bb429c8189044a0d64566960314ad) (ReplayFast.packedGroup 6 0x3a413e8a1306da035c0a08157019a03ec44f81ab294a3862007c295011e0d949a28cad299e534430c8ec506da035c13e8a131c35001e02c8006800300045544007801e0094044806d012e177c1b3808f094e138436880250112121c29a801103ba145401a909d2fbe3c242a896bf10562c6472c81312f46058ca5d9541000d00d61b3808f0022406cb6a80351eba006c1a78a411629025e2538025001e13840368089090e004404d81dd150229f428a96d50c665a6c30c86d10ff6201cbd188b7221629e404b85731d0d026e01285df011101c60008fcf151d01b604484a70c8a084403881dd006b004428a84e11eb65b543ad400f804a0224310852f2c06003c36183bf006a01b428a967b011720acbef406da80a0d2c29a8a63008b0cbc04540358a5e003c1df9603004a022401a8a711e122a3a01ac52f077e1b0cb01971114da3c24545400fac0600940448487094e003c5548035154a1d4409f84e119f6028a01ac6d10a6a129c32284e1006a21544038045023604fc37840458c721b849018a86806b09d430486450c4255d455183fb01c60c3c0368119006a5ec2007c52f0c4210340128089090e14d404d86d10d620974311887310da21ac1ca8825100a1fac97d84af07aa0e1c00783bb0fee1e143cf827f008a1454718400f81e2003a04dd603004a022400084a70a6a121c2b086b101461d4436896030a5e188404d811b0de221cc43a91150ed220ec080855a813702cc52d88e911ca1b44310840d090e14d40529015015e3fb44f280e10dea57fc18a83170b4a5234af683b303764bec11c8811013620ac940855a81c31b44243853510d621d443b87eb0ed21dac25797df070a0e0c07e81e30612360a059d2a7102a22d2057c221006a29b45088a5a814b1b4440988731fb212b2051d6030a5e4d8c2708f5b0a2a062c5458a111fee02cc52840898022022405186210a5e580c0528a99154202bc54e87511fee4d8c7ee80b386e221e2057c2750da209742d8862310e60e54412864f21410296b0181c68147022400880a3014a0224057875b00221682057c0110ea22dcc5e68aa106ce1f1c3688175021e144c59e870101c1029604484a70022029405781890c3225240598a9914ee043c27080ea8313129c00881c510de062418f8d9d2d9d062600881c5094e0d9c39485b90036043c270851319fe06245b78bc90da203820c4c071069e002209dc34f003502be04481c881470a9405140a5811200445b980a501462a82052c08900222f341b387291292043c7fa851317ae3db41ce807b08d2202400d87fd0456107a044c4a7011247cc7e481691fd5022600885a10da2016425380111542213428980891fea5e8c415801119a6155a04ec0590c3a004459e8a670b425cca012c0af013a1b0c30e86d70a76129c008805902760294297922b077e0d2c8bd88910ff620444038189224e574c15897952c265cdc5338315062e0f6401282731ae10626008810f013a02bc253813b014a14bc1df86c324560d2ca98818a827714ec0c4813b0022043a09dc40d00b21b0c30e853b0022063c67a84a92cf62a74448813b21722a6a0c4c487033e433204ec0af0139038635884831eda1ddc03d880b050e03820bac6b1011e0d9c84e851303120a542418f6d00f6202c070c1a510ea48d416740af8dae023c3978ac8813b14ec05783cd013902be02c853b0dae02bc0f493eb02ea14ec36b81e927d600445338a9d1532295410780190e6a22444478811100e3e5caff804f065a169454d868901c107a633e86b114d2083c39a8f9d217905d602c80af0dae14ec008860103c645eca98889114d2293440387192bfe05d420741e3869e298a057c6d70a76129c0c4813f09064fac05780a503c614545b141e386ca1cbc310852f0a0a004452a956d0aa226e20ecc3952141072615281c78022028a0dcc3092f29062e02c8a6282771b0c30e81c682331c0c06783711fda3b443a18cce815f148451d4099994a3f4a008c52d0021015627d80a8807b49c413d40119f4a016420282a9007a00442a6861f2fea552c28687510d521a6c02a8a65165e2c6cb01884d030a5aa459540558ea2138429e8e59297643640a8814f1346501404c81b8802300f41548fa500b2101438184e514ca29c429e86d700aa29c453682750c12323c008834b1c0e1884282409986ce580c31f9355116605344068f9904a6577408c8780807b3e9402c8405069e00f42a6861f2fea138428686a9026248ec7df87df013221341b38e35297622cc0a68381061236d204cd23b1f7e1f7c3a885bd2f322f743ce95dd13c900f61548fa5080a1c0c01e80558c3218d402a839709c20de471e9453180235ba01ecfa500b2026401e84e504ea083c1a78a972bd214f43f287e70f661da4abf808d0ab6119421e813a813301647d282a9080a13943ad805515622a4c8f98ff3099a188468081e280f305640ec405580b204c42968fa509ca0aa402a88f110ce2a5c53888f5151e1b4429e834f24761f543ec8fbf100e1da43cd87df0de21bd461a855b2fee062c2de8315015e148494040558a7e1b348bd8891111e22543fd88111f2e1da43cd923b14ca298cae98fc30ab634040c5848316fa0ecc1eb8465015e029404c831500aa01e474c41798a4a148c018409d813a19140bc806d051e072411a875d05c1))) (q (ReplayFast.packedGroup 6 0x148c9334035800200c4218803514de29342cb92a723ba1eda01ac001006a3f7401896cb14ba492c7d14035800200c4b65852914b900c60008a5114c65f445464027811e01d41e488f2804b00047344019861e276a008c00101c9003e00080d2801b073414e400b800214fc29e8bc4800f00043ac80d4800b186c31a914d02aa02ea000c00700020014005800f001a0d3cb01820f00221c0c0878b8f03ba33ac1c684810a72267a007c001000a002c02c8a8e801b0044056400b8002001c005801100c62c6c08780591506329c0228b8a801700440008063021e002c0c596030226329c28b811709d22c8a005c34f041e0044087829900160034b018f7b0fb6044a005c011008a043a002c0010022043c0028b2d0015003602c8a8a80170044031818a800b0004008810f0a6e018c00280070e06580c01883f70a2e18540058c1916361b340068a330e6e3e244108891112e0acc86687cb100e1dac31b84810cf61a241c68ab7061e543416e85a503764a0c50196eb04460e12006c0110002018c0878517000e1c0c60c8b1b0a6e28cc41090cd09020e346218ab6801700440878063165a2c8a002c00100220014b0181dd0646043a002c0050022018c0e98a62800b0d3c648400384e243ca000c00b2c0614bc0018621000e0164002800d0d961b3c007800101a22ab2007c0070016000c310852f00b2001400686cf0da6145400c86c3280a47ccb88834b2c0614bc310870307f6003c7a08025292a033c13a81328033001c00580030c4214bcb018059000a003436786d30a2a00643a8845c8033003c29c80250146006452c402589c209d472b90d91d9d00668bf94950a9e03dc1b88fed1da9003e5498a5b01562aaa006c6b30a5e14542428621001a21b443a9055100a1da407383950a7213c475d918e801b14e435996030a5e18841fd800d1006209c07395f9231d0036885979500b2145424290851f7e4b04006807125e900362d28059061e00342f393b125ce45fc5268a590ea20efcbda400d82620164008842f27623ea4608917f0ea229b2002c6b30a2a1214366853722920034401846503b2039a001c00b0c42001c008852f2c06000c02c86b315421b340078a99000a006453393630eb600940938a552ada278cb5d8891100e009c0278a9a804f004402c8aa10d9a16342a392150ece16940dd95c0804b18bc11089e28033183c00880591522188419484751fba2a7400c8a9b004a18bc84089e2804b004402c8a9b0c620d3c10783290d9a1c0c399932510d60fd488585ff0b4a57049a381d1043d0066027862b0e6621aa007c007001614bcb0180030022016455086cd1522236c46b86b3077e47cc53380190eb6083c0db8a9b0c56419c399932b14be223c401886b186a0c547cb910b217a16942d68689052246f41ca84a101de1e246b88273201d000eb01801100b21acc548829900220164b01852f153a55cc54d8003077e028a001c0111fba4204001400b801e001c008802506ce00d40058185165214841a7801b2daa01b2005c03d109a144c0058f950139002e01e83671f9202943ad97c1109a144c00887032d96002c5b98acb16da1b34833838d11221204bd1400b807a0d9c7e480a50eb65f0430e80110e06009c02986eb071a122c005807b17a618b402680ae80f71c0c026807a80a7004474f862b15dd009e107803d06ce3f24052875b2f822134289861d011e00440138e9f15de1b343999067100621ac4478c4f1f2e1a2485e40278c2a0d3c10786b306ce2134289861d011e1c0c375838d09160edc00581a5004e08b43d887fb012d009e375861506ce0d3c013820f0e021acc381826904d602bc31b821902f602142ff82e707ea014c21d40af802201ec51b40a580225b5201ec367002200f465380a5161e002459c96d503850296008834f2daa006a051c6e30a9e4b9c1e78407039e57f4873403d86ce004401e875b0276028a01ec0110e06028c107834f007a12043408689071a3a7c68c8e7f0d1642f43f990d321c6225c2d2906725ce2bba051cb0f166a2e0c6198c56807b004401e8e9f1a3239fc84b8c572d322bba01ec703071a517c1b3808f213a144c008803d1f2a2dca01ec367011e4274289803d046a3e540088bcd18c62e0c2d281e6807b0d3c1b3801100f62f3451b839d04d63c4475a947f007901ee35986eb0c320d9c366807b11221fec40381b9087501ee00890670e6a5aec2998407146100d6003800f004a0d9c047801101464274289803500db3e545db403586ce023c051909d006a144c14a801100da55b495d814102ae056c1d38309036a3e5457a97931c6a347443b8229287101b62898f9506ce004403686e70dd6076c1bd8fcb1c1501b60088b73052a0d9c04787f500da05240748481179a0dec0d181a500f5028e0088ca72daa16e40e240258022016454884a91f2a0094550409b8d9e5e5204bc579087501ce13e8072801f5abc0074089993a2072005c00b091a08ea036c61d03a901161a78044801f003c02c8007030a01b41b380470111011629c8044811300447848025163101b67848a60801f016400381850a2a003c03683b5150101b60088025adaa45fa007c007030a14540078025011e01b48e881d7120d01b609895da806b0a54047816302a6037c0644025852a023c1b286e320363b14463817d0296) (q (ReplayFast.packedGroup 6 0x1e520f4c5230a32043a0afc15f02ca3da200bc01722c5079e24c92d483b7451c8ee804e8013153ca4a87050012016c239883704ae45520e0d7551366566a0bec54f22ad05d60158161807a4eb2089c54d1b8242aa06cc02b257d033682a87650af9028e0fa810e80f700f4962402b80f600ac29e80a31eba1d1479840a38e761cf479640918a4a1464565407b8dc6138202ec361005900ae37286e10dc600ac3718091019a0d6437180910d6a1b940be830f0dc2044c34683810fc61f0caf9805d01ee17dc03d40918dc6028c35786e50bce0d7404840a38dca1b84371802a81234d7c7d6402b9d8a02440be802b13d90246762836103b6028c0898175061e070404894bb24ae496474a40a39d8a028c0c2803f00e700f403940a386c214941ae929f0036222439d873d0ed63c3419583810a720362048ce0b0e7a383a02dc1e90146016c58c809102c22ad40f3893118a606120f3c05b163214fc8bd80a3131607a40f3888f0eca05e438a41e9827a028a0f3c1dd00b62c6405181e70e9a06120f3c0a303ce144c28e8fa5161d079e05186b900b62c64b5a975282c3058458880a3195607720b0c0a30c260584047805b16321abc36c835d243215d483495f7110a2c5450185db0f6606ac7d8416b900e5e540ee416194c20c340ee805b1632028c35786d90a46401cbca413d8d72077202dc0a300b604e60c2853d2ff60772050c519276a20a482a87650141016e02d8091961e14e405190cb03b9023632281c680b7028c244854b00b62c5420294c90a2607745a593c71405016e37184890e0a028c02d8ab5148a2984022831307021f843b292e91a4e07a202dc633279e0b643ca80a303ba32ac5888617050901460d5813d167a014457a828d01c64eec0874051811a04f4048826904d628dc31b805b0cda079c30b8bcd0b52014202dc0e31162220c40386af012209ac51b808d0b4a01445e6967d23ea2f4a028c0511542038c09e8b3d06a222c444291150d5e02441358a3704d2184c04686b70aee0e540d2813900b62dca09cc6370526186c66d843f0ce22c3423d8036812302445e9805115420a4c046813d167a0144550808f01c61abc45886cf04a2220c0d2880702c20c248eb86f302722f320b0c0e30d5e04f459e835104a20694367801b011a0144550808f05a60584087816b297e2f342d48e6482d7038c4588883100e1694885409181c61abc0878091011a04f459e820f01c6184c1a880511542023c6678fad110a22243d9876b1f622f340b59347214a28da0b5d115027a2cf410780e306a2169419390e304622dca048c13d167a083c071861300a22a8414983510a264b3c44288890f661dac11681a5282e2c32046c0e3027a2cf41a8805115422f5c08786b90eb629ec44188070122591c107827515ea2dec6678293034a05ac5e99347064e023458690810612566c5db408d81c604f459e835117ae043c3ad80910d72591c57a816b17a63d9c13a8a7b110a1ecc107957f011a07f49ae85f926ae1eb421b416b81c604f459e8bd706a209d40b541fd811a043c07181b516e6598c69c8d05293a20e47b3862517a504f6071835d00a22a841b081fa80b72afc087405183fa21f47df805127062cf2028c0e306b607f444187c3110a1ecc02d8af505120c2c40f8bcd00a204f202dc1fd11061f0c44287b300b628dca9b8bcd00a2024202dd4cb06c22a840fe88850f66532c4578bd306c22a840ff80e30696016c3e18345021d07fe07193b91799016ea6583611542014402d413d81c62f5c35d964d15e9016e071835b17ae09d401e816b05c22f4c457813c80a3038c1ad8617062622c4444876b00a204f402d9670827b0a9424e810e80b7185c44d91772ab204f402d405181c622c444188070626184c1ad86bb054a06949f98051056a2bd434197eb0b4a3f1451b86371136447c22281ab0cd507f67d080e283f706ac00d41f9836e11b2097c3f3025e010206dc36104cd000600080da8077000401d41f7800209020fac001187907ce00090fc83df000479e41ed800216d20f5c0011cb507a60008f9083c700044ba41d98002290a0ebc0011ea9074e0008ebe83a3000472a41cf8002353a0e6c00126110726000877a838f000423841c380025dea0ddc0011bcd06e60009106836f00048b741b5800245620d5c0010ead068e0008758833f00044e3418f80022f920c5c001158506260008af282fb0004574417b800228d20bac0011455056e0008b3082ab0004537414980022cea0a0c001176904fe0008bd082770004557413380022eb2093c0011441046e0008b0882330004525411380022ef2080c001178903f60008b5081f700045f540f780022f02078c001160903be0008a4681d700045c240e980022fb2072c0011699038e0008bd881c300045ea40df80022f9a06ac0011395034e000836881a3000452e40cf80022aca066c001152903260008a9e8177000429840af80022852056c00116e102ae0008ad2814b000453f40a380022c5a04ec00116fd025e0008bca810b00045bc407b80022ee2038c00115b901b60008ba880c700045c6405980022a32029c0011649013600086c8808b00042cb403d80021d7201acdfd1ec2060c6bc4031800200c401e80352d96294c52e84310a4614f4513403d8002293401a8a65020600c43698a6f0a7a) (ReplayFast.packedGroup 6 0xc4c14385d10c561c4c52c887d11723dd4ab485e6850f136c0dd42859b3a561c73e85d90375000ebba80028057191401542838c8a4d32108c2110005087e10f8002842b085400142178c8a085a063c0c7000507d60fa800282fb05f400140098012000a02ec05d000507f60fe8002850342a40014005800a000a00ec01d000507960f28002806700cc001402d805a000a061c645018501f603e8002807f00fc001427fae76000a13ece6b000509ee229800284f30ff400142779fde000a139cff1000509c680b800284db301400142639c4a000a130c3c70005097e7d7800284bb15ac001425ba98e000a12cccc3000509563228f9884a715a4001424f99a2000a126cb6b0005092e7648002800f001c001424598e2000a120c279000508fe7258002847b336c001423b894a000a11ccc770005072e0e58002846f317c0014235ad66000a118d7290005086e43c8002840f5f540014205afb6000a101d6dd000507e68ea800283e7603c00141e38b0a000a0e8d7310005071eb3e8002838b1bec00141b7979e000a0d1cf030005067e41b8002832f1c3c001418790e2000a0bad3ef000505b69d2800282c308f4001413ba296000a09bd157000504be8a680028207424400140ff8b6e000a07bc5c1000503c6332800281df198c00140e98cba000a073c65b0005039632c800281c318d400140df8c66000a06dc61b0005035630b8002816b11e4001409f88ee000a04cc4730005022613b800280f719bc00140738cd6000a01ec673000500ae015809f04f900ae001803d028a026401582671e8257640b48e18805702646678743005500f604f803d017601ec01e81d1000602640398ecb08d202bc42b835d20f501ce03d803d03a202647cc8e1a807b027c01e854d2d4d00f601e8089000609f40e281f9042e1abcba98883110e201c3b4864722fe01ca044c07b007a08c40ba81d2805700ac31f8088813f00f4118409984ea000a044c03d0e9101ee01e8003046a065a021c6b301cd001e1fd80068013518c00440138e0e004a01ac14501b5009e103812e800f186c5904003800e009c021803500062eac044807b0f3a14e4066979c811300d40038043000628fc591402780861514013406d86ba07ea021c003008600d403697d1164501b601a806d008602245c5809f00060d7401a801b06c2026204fc0350006068c024809985be2a2a044c035021e010c00180350132027c54580892615027e371803500060d7424488ab058a1fd409894c9164648b428990d311124ba204cc003006a0d746218baa808700d4001804300da1e744988a8b06ba02645d5853f04061dac5ed4099806a24c4545854b2bba287c04c807b1645026600185d50113144cb9081788087010c036c035021d010e01a8adb008600d405a8baa808700d45c584e7000500d6001835d006a00f400d4035807a01b429980030a46010c0a88169040a374401a4043808601b429c80890132000c2918e6102ba56b204cd17f17650226036853f0a66000c1ae80430346086c5e19709003501b6bfd800280875ff40014027826e000a003c35d0007001c070800301ca04d4013806d03c65a42001c0030262001c070804301d234f40364043800604c4013800701c201ec078806d03c6022496040038006010c37180990276023c1b082950295026606a804306de01ec0788027054a0c2c04f874304fa06dc7ef80991d5d027e04f8043804e03a40d1804301e24aec151813a81ab009c95b813b06b2035407481a3189a010c07840d5a92a000a04fd17f0005010e8bb81f8804f001c29c80e0800f001c0c385330006122402180e9013e1b8c3ce8fa302621724013813a813f0354021c53f000f000c2a4800701d2000c2448fa3278e04c406f804301ca42e44478f97013e24c4969813a813f07cc021d6fd0005001e0e38003800614f407b4003800e0394001813101ee027c070804302764b4c3ea87d910420a2c38086b502d9010e0038003013e03bc0748bf7020603c43728705011e010c35e40ef800604c400380e501ee027c0708b492475027e00380e5000604c404f80e92c3a45ea04fc103016a03c2003c003000e05140704007820603c403d80f70a8613b40d185511e6a0dac0034003813e038408180f10006035607480b58dca058204fc10301e2000c07480f700f60394ae6806c800703dc397853b0346000c070855101de37fa001c0f70dae14ec39a888f0e5e040c078800300da04ec04f80e522ee001a001c0f70dae14ec39a88950ed22244408819f01aa01b47e1926d246234042ad80ff0a260f5c10980e5069e35c405a800281df08dc07b86d7020603c409a80e522ee03bc31787351126405426c817f213508de07b86d71022224439a410385b203dc3ce8103007a18ec92b86c6846300ac82f40878c7e021a116d2cb01f508a6720925f1e61089e83a88c32de1089680787892c52377a111c57d021d087e31a84770be2397210ec8290eca20ac403804f245203ea10dc53f0a722f5a10cc26b03a1085686b8672818f031c10a4217807a333a10ac0c501721622108c36d16ee1a4c3828d830d4a1ef426593df1c7908363688f83013e21b2105c6932b61082630885250b9908166eb8f61030237f2101c889112e3dfa0ffc823111215f2024c14504260d8402441fd80ba035c95d41f59262)))) (q (q (ReplayFast.packedGroup 6 0x4ed2011c0010a72008c35e82930902010c1b6803f03ee4ed459b88288087120429c80170e0a014c28a96bf2fbe04c4415882900ea1fec403905500865a5c1ca805b040a06dc11e829102ce070472c854f02b5008e011805302aa1454bef83130b9e20ac0ad88070a9e101c04d8a028047005c1b6949500460164031835900ae10cc2e7826b03ba08840e9402386da525414d8539090a5afcbef8131105620a482183490ff6201c82a85ed00865a5c1ca8291014a3e0c0c24019802e062403897df0a721214b5f882b105220cc09a87fb20aa1dac0c580432d2e00ac1ca80ab047a026414680db036e24e400c80d1063e059c1c28359023a369200bc0150a9a008476d40018c7e1b94013810f00020524015836d27d252542998141002e03241ac80571f0609ac43a817b0ed208840fb8556802f18fc9f4853306da00ac37286bd007e08440fb83090aae494cacd40018dca009c194801700021af4011917f20c21384022c5031bf5008e1a786e5004e005c00082930d7a023c194810f00460c240228bdd02f50116372870506e25774a4a83010a66140c4b4852680470e043f187e1100e3e5cb009794800303240008022804f00849d64017821e005c06496d1041a05ecad58140802f04c43728705011e1af403a801706e2525471e896900d63fea00bc70502621af403a808f0dca009c2a78017008a39743a18e3c808b04c43828969168e35bc3a18d7702fe3752013c70502621af403a8293011e1b9431f9061004a009c03d814112d214f46e980451802036c0dc80bb1ead01ee0bd8293011e18fc3828407027e18b403d84d707660b2404b80d518025e8409b804504d606e405d8dc280f715b46e8845e804f1b94830946b02621c141518e59004e0bd429e82fd0282101c269813f0476383405680bb01de5754431407589c22d9c92f80c104ca0a74155823a80d74af46b7404b8a5200c403b8a5480930d741b6803126be22c2019d7fd021d00a600a80bb037238da011c34d195d00860d58025002b15340148fa3005200cc0898021002a263c17a81030812008a013cd5d1bbe060c72c4023810e096407795ec802b00a4010819b0dca4bdcaee80330226009c38280b71f4642acaec869305524c6ca4389af02e601ac03280d300fa029c58680d5002900860148033004e00844558031063e389a010c0290066044c38295ad044e263c01180e90041008e0148033044e263cad6840502261024382980100460c7c8c8804907a225c405e80e52bd9008e0149505080a6004a4e8033044e263c2378d0f004656b485586a90d26576408980270e0a37640188049161a25c40d4823701ca38646308d4b19160f7c6ec8f5300620df41528b0d1c6a0b1c1128d84806700a401995d8808b05fc0c08d74806700a4019816904cd00ce0b480290066058c02580750089012e34d849102c612249ef80290d52012c03ac40b02564af49b68258809700a401381670cc2043401895dd06065e849f98cd4806742ac014c02921c200a40a980271c7900a60258153004e00a4025814509fe1c140ab807502ba02a4019407582ba38d403a853d1cb101d61ae81ec8097012c03a814d028a050c0de815100f606640d080dd05aa198203dc075009605140a180f100f64af412c407b80ea053c0258145028603c413b8151037a52ec0a6954b004e037c382833b00f60114aa585eb01aa14246da83af0d5237ac6cc833100b22a1c0ed8a8881e306f406f87051ee2037403d80e9159d03762fe97c31b1901ee20285fe80eb012c01387051cba381407480210be9012e01480270f0649ec83a80652bba040c17a91df0096381407795ed053d012e014907501be4fa417c80270f061c1427f85011336012c5f94033808a38d2014c02701be1224228803300ca443c01493e9008a3e940a9815d1c6900ce06f93cf004e1144244870525b600cc202814503ea051c025c045041638d2019c405004e114406e80df279e0dc4085806b00664b6cadd84890e0a012cb5586e30a1201d40188e2680eb023c03a82af071208c2019c0df279e009c22884892b76423c96d80f101de38647028e270a0256c41be8e34804f0ac4270947f00f6009ca558123025a1224855854b09125bcc07880e50a96037c9e78405006613cc12b91de80f7101438284e10dc6037c9e7854b00f608fc123925f091249c4a3f8509006605140ab80d5009a2fe4084901d008a388401895dd17e63122123d70909c108fe2708489215501ee270854b0bfa497c3c385ed01be13842a584890bfa14442848157279e091c371927128fe0ad411f807b0082476c09184df29ca12242a580df279e1b8c38280210542023c166858317f10ad627080df279e49c4a3f92b08563037c84784e0855f057465c4223903a220c3db822282071b940814029811e1af401442ab804a3a32060c08f0182131a058c0b11a450aa66ef82a39cb206046d942a1808a355a14fd54b010d0a7605d81b91a21000e1bc837705ea000a073c0e700410a6629c80e2852f5c64231405f828a1c1c295805f033d0a4604c8938851f12fc2a8428d805600fa144c0d5189d0a1e01283388443036c11042859f4615240a183ac837702ac18580a480630a1473e8019062600c200cc1bb06ba5ff43db85e71112518c3b590a500310a160dd86af2b0e0a14366835d061e) (q (ReplayFast.packedGroup 6 0x9e0008b26804700045d3401d85263ecc7fc8302802b0a4c01583612a12007401688a529765e840c68279049600cc0ba4009800206aa002c6110a4a312a000c027000a00040118329000a00ac00a8009021e0c3cbc9886b10ee1fac3b584ab070a0504030826b02f5002601180050056005429c92af009e0c3c0318009017606e407994bb24b23c0477681cf1e09008e002802b002a028cbcc92af00a500160158015000a00fc01185330a7a14e406c86af21662892011c02b002a008c024810e80470d740158015004500fe0138005005600540bb835d0046043cbfe8684804707a40668829276900161ae854f0dc600ac00a81e9000a58b400480bb0046023c1b082950296035cb284023863e00c4714925f1df50026a4a836f0a9e58b401580df0e0a05f406d803f00fa300418f803128fe389a002d495005600540f480050a721c5c004802306e50016a4a802b002a043c3db887d1f7e008c002837322560022024c02b002a0d740028c9d044500361bc837701a600340d98fb2808f10dc69c8028806705a48e3402b808e00cc002802b00921abc216404980a609d418785bb2f25011e01995eb000900ce2cf8275199e00cc41f8e5c802f005c07081010052002c09980398da203f429081d90072063c5c180fb0dd2481a01cc6b309061c0401c80cf05165fdc415827f045900e606a808f2cf61a3a010c02102d9005e00b8039005211a42cf8f5104aa397201cc01709c2024c0e680c2802f009c00b808d008e06240e18049007204440a0853d09c2064a024c1410a7a00a423484e11e9a344c7944047811a011c0ad80810051011e0008029008e04a408b40478052181c23484dd233500a60248029008e03ac02b808d030900a6014805b00d6012402380eb0002005405681c90a7248b43ec8821037213f2014c049008e03ac00082d9005206ec035838100961f8a014c047009203ac015806b00020b6402b81850dc6023c1b082950296035c014406b8092011c075800100ae06141a7805b00c202bc18786d304d60e140b587e280c300ac0044057808e012407580570056016c0008129002e02b202bc049008e03ac00a80ad0002013e45a80b3061e205c33e87cf25f901260278047009222243b5835d0702015c1898a8080af013c02b805b06c201b202bc04f008e015c540831300ed015e02780472f322b54357835d041e3eb443e8fbf1ef62dcc4988138809f077435c804f002a06e41ae87151106201cbc98004809f04f4015805b2c8e0012024c35d0f6e0772023c0470a7e483c0ee4047808e07bc02480470156013c42585330a6e00d4056404f808e02ac448804b900e5e4c0ee4049808e02ac17580a4808f012402380af29960dac8bb96b10372437a023c53f008e02941ac81e68093011c052805b0cfe0772023c049015a012c02d8195008d012e02480ad06c2011e02381dc80931b34024805b06c229d415f40499262061429d917b112e1dac4478f971122201c38386cd0e5e06ac04786c50b7a19f437885a503ba138413f80491e623a8404e876705ee013c0578a45010a09242478253046101264038811224e584c13f859101390116018831f1c59010e0d58072806752ec66e402785b2001200cc53f05310046008801a800b000400c80050dca009ca35853306ba1abc7d688870ed207a42ab40258d5e164a002c00100320dc41b680230dca009c1ae8287000a05e4012907d021e5ff4512400586da0dc404c80db00661d0c00780050036081c35e816d045e0a42019c0990e0a065c09b81f305fa07e412f4023a92a0dc41b68023004b146483e85290565008e011854f0dca009ca4a836d22fe00941b8840706ba043c0bc87b720fa220c43e82b314621fec4038fbf00c21b14367922f13c61a24517808f0511008e2a786e5292a0db48bf802506e218fc382817d0132067c06d8245032e08ec17e8083049e1a9c0f981b7048651fc2bd84d302c2391a00cc705004600940218033292a153c0248045051a0062024c03300460094000835d0a5214e40ff980300121dac1c1826b13d501160008023004202440198acb0d5e0114a3190b313dd0116011802100020d7442b88890ed60e0418a8317110e1da443e8fbf11061fec357890b121e010c1528abb0aba11ac233876f0f0a48ec36296290d12127c08740338046008400080330122215c4438769008a5fdc57040458122571c42b40338086008c0108001051a1abc0198ab901422aea019c52900662b82021c00100460094010804b00865254004804906e5010e018831f00460094010800106ba010c71092cd008a054c0a78ee503460242022ccf30239010e018800106ba01142898042808b00c418f80230042000402281e91c510116018802500420d740b281a30122010e9af92e8804745fc0118001002e010c000835d0036005c8bf8ae10a520d8455c40438d5e5ff4050810e80470c7c01896ce80330fec09b80db12e1000600c8001004600ac012917f10de138472e8283042e09bc1598f09024d008e011804322fe1b94270818720c2000409a8057008a1af202bc1350a7237ec72e805702a20d3400d4043800214e401181350086015c18981a680af5afc02c40438002008c00b86bd0902023c09a83290a721b9431f87050086144c0dc81a301b6025447c85271fa6057a021c539231a) (ReplayFast.packedGroup 6 0x1da4441880702de05a4003800d013e098410f80131406008c2998024802714cc1498d45238600b2008c0110001000e000800300230d7405440038022004c0a88015005637442b6930f1e66098c00140158bc652447ad40139cc20046015800d01c2000428c852500a200a4049840501b6068c10d80790151001e015800106ba02a4003836100ea39040b28169034602cc799400780560c7c0188e2d02ca05a40d180b3000d0036000835d0a7e00ac3668001001a174430887310052224410388070b4a45ca006c0010d5e168c389400b805657fc29e85a50aaa119401e400780620642000c00d003200040058011000e3974a5d8015002603240378058802b00ac0708069016a031405c80bf1ea209c40978d1f1a6a00a2009c02b1fa6063477f81251b460ab400d816902ca3d6c0d181b8800f00ac03884b7097a13040098ef91c8231740038015199e003c00b82190176398200bc36b00890056007802b002a0dac04494a7006238b200ad5cf00ee36c414d8c26802700ac070806900ce019405a8239001e1c2400380290026390403b86ab002a30fc9478c7d04ba15ec7424015805609c4026401380562704a48827c802300ac7ae8e63018e3be2000c02b0002017400880130052036c09783fb18ba026c720401180560034008800100ba023c051829318ba02b472e401380560034000805d0032005c447905511520052008c00119f2002a000c00d00220064009812d1eba00ac008800d040e006400b88950ed2000423281b90ab10006015800d00e2004400980f90256307408f812d01c252ec02180d519723cc400086eb00e9004e015936d0429004600680110452007c08f8012803f00ac0c690d7018e02e409d827d00e217a426784c90149004e07c812b183a01d4039829302be22947d9960502d252a40234011805652ec006801901324dbc09083e701f230741148075114a3ecc00b81690b36223c0f08f97003e043a006c0112dfa00347f5800b00225bf492b8f312976051429f8f5d0026006c15f878d02ce06c46a4822b1d0d004e01596fd24ae017c014814502ca05a419b8d4913ee3d6c04e8419082e123c7a184011ea10046009802900425cac92b800b0a7e1b3400b8a3b112a14843b480110ab6059420b8d488043002c29f8e630a923faa009c02b07fe14ac06d870701c204bc04c964909c2086c04d80131c7900360158707001a017401a821329fa0d840b18054803f4ec40294017a2f6002a00ac84100a5004e01580db0a565a140a781be801701b4005809700d60024048800d8056029a005c06d00560054070801f0052008402b86cf0116020c04f8013011e012c00b83a9001a018400580390056005401087070116020c06a80130d26023c00f801700ae1b3c025809f07520034270800b005e01840578145012900be20296f12b623c740a28092801b00ac38380e1080a03542ff96fd0a923e8c006805b02622dd40cc8063052e161c34883b30b4a0b0200bc02b0116020c00a801f00261a3404f80d501c2005ca4e802f0af6152476680432792041ca194017802a004c047804b0d26008402b86cf080a100c1c9806100160ecc7e187eb10d63e0a009c0150026123c04640138056005400f808b0106004c04f870701c2101406a85ff0752162c05081990922079400b409f80560354070809f01ee010a050c02b011a005400f808b0106004c005806109c21c1c070840501aa17fc01080570d9e02bc2c58199035a144404ac02b001237ec13d8d7702fe499a046c02b002a007c04580830026002c030848301aa008402b86cf015e1014017839307663f0c40787eb100a21ac627402f80160184359801f015e00a41ca980b0ff64bd2009c02b080a038438386eb091215247d18711078a004cb9181ad005e0a1421283a5020e50cc9ce408b8042015c00f8b83005100860158015003e02bc07080290dd222e403086d10042020c0059206804300ac37481cb080a038438380d50042078c0e380ff0bfe1a4c11a825b033a111ca2c81ad2de1013e01581cb038e07449d9816c803f005400f9227005614acb2481a302b2053c050401f8056005429580db0e0e1244247848901c202640d1819f047a010cbb2809507da08bc00f8021049a3d3a01dc02b00bd00560158009016e0184027803b0116080c041968f00523c2400a805a8117013c28a808b010602acbef408b8076013c00480b700c2022c784805a811700ac06a86eb002a075201dc02b009e145405b8061090a0234025803b0406015c2b186cf054e022a05bc4a7009e14d428a807109c23d5c67b80bb005600240e240b38a4a00a2006c1ad1f450006000800c8087000402140178002005a01cc001007100660008018815f00040eb40ad80020a3a001c001000502ae000821c815300040fd405180020142053c00103f9002e000800a8077000401d40a5800203b2050c00107c10276000826c813700045f0409780020762049c0010399024600082b6811b00040da40878002270a042c0011369020e000818e81030004599407d80022efa03dc001145901de000837a80eb00041bb407380020de2038c0010aa101b6000813280d7000408d406380020462030c0010201016e00080fc80af000407d404f8002038a025c001019d01260008b44807f00045dd403380022f7a016c0011741))) (q (ReplayFast.packedGroup 4 0x2a00ac02b016a032c005c0731c81001600980030a260004008834b25d2220c403816f000e003401b80150082001414982d30d5e1ba4027801d1ff2041c03f85a52bfe192c01f40058056004c0038037002a0104001801102de0a4c16981a50a2600041a592e9110605740b4808f001a005c06a800b0d9e001400c80812cf6009a00cc293020e4ef461381051b5d0016015829305a60694357825104d204bc14080290b4a0012005c02b25d2221c3b48883100e03843578a0304a209a47208c5d04e60a04073800b1b5e041c03e40178056004c0038037002a010408a8003002205bc14982d3034a144c000834b25d222143d98169054a003435786130b96081c0148017140600cc043820f04a2192c4c8915d03e2361c2d980f4802f000400886130026001c01b801500820454001816f05260b4c0d2851306964ba443e8fbf1106201c44287b302d200343578d450b5e0124042820f22ba08cc6c38e65002e48ea00ac02b000600440b7800705260b4c0d2851300020d2c97488890ed621f47df8883100e22143d9817102d200340ef81cb190608040d78ccf025e184c0588d87005200546a28c3500920214107923b1cca08cc00bc5ad03d5005616981a5054a00cc043864b132216cc61a80f4802700ac0018513000200441a592e9110e) (q (ReplayFast.packedGroup 1 0x142001c00106ba000c01d8005005214f4104400580060004003800d0d5e5ac4b7e90b300f5000e007802b000600440b481710026001403280150482) (ReplayFast.packedGroup 0 0x12000400680030b86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39817 : (runProg 6 (evenMask 217) (s39817,get4 s39817 0) p39817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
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
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h44 h48 h60 h64 h78 h86 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39817 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),Z5229,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),Z6006,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R Z7400 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5362,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨(R u57 Z2921 57),(R Z7530 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4330 u106 106),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1390,Z5501,Z1390,Z1390⟩,⟨Z2330,(R (R Z6688 u44 44) u64 64),Z2330,Z2330⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7727,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4592,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z5701,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,⟨Z2605,(R Z7071 u16 16),Z2605,Z2605⟩,Z3382⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨(R u22 Z1077 22),(R Z5275 u106 106),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1948,(R Z6150 u44 44),Z1948,Z1948⟩,⟨(R u117 Z2787 117),(R Z7434 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z310,Z4194,Z310,Z310⟩,⟨(R u121 Z1279 121),Z5396,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2160 u44 44),Z6502,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z2940 121),(R (R Z7626 u44 44) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4368,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5546 u106 106),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u48 Z2359 48),(R Z6790 u16 16),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3199,(R (R Z7762 u44 44) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z854 65),Z4644,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R Z5778 u106 106),Z1735,Z1735⟩,⟨Z2662,(R Z7165 u44 44),Z2662,Z2662⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1155 u31 31),Z5303,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u103 Z2004 103),(R Z6298 u16 16),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2847 117),(R (R (R Z7460 u16 16) u31 31) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4248,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1327,Z5427,Z1327,Z1327⟩,⟨Z2222,(R Z6549 u44 44),Z2222,Z2222⟩,⟨(R u57 Z2956 57),(R Z7651 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4474 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1495,Z5573,Z1495,Z1495⟩,⟨Z2413,(R Z6862 u64 64),Z2413,Z2413⟩,⟨Z3246,(R Z7810 u44 44),Z3246,Z3246⟩⟩,⟨⟨Z935,Z4706,Z935,Z935⟩,⟨(R Z1791 u39 39),Z5812,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2704,(R Z7229 u31 31),Z2704,Z2704⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3835,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1178,Z5328,Z1178,Z1178⟩,⟨(R u103 Z2028 103),Z6354,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2901,(R (R Z7485 u16 16) u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z428 65),Z4294,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1367 u31 31),Z5473,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6626 u64 64),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R u121 Z3036 121),Z7689,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4512,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1532 78),Z5672,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6943 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3319,(R Z7850 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z973 4),(R Z5198 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z5858,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z7303 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5234,Z1023,Z1023⟩,⟨(R u117 Z1914 117),(R Z6026 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 (R u22 Z2757 22) 53),(R Z7412 u16 16),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3879,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),(R Z5377 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),Z6453,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),(R Z7563 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z535,Z4336,Z535,Z535⟩,⟨Z1394,Z5508,Z1394,Z1394⟩,⟨Z2342,(R Z6700 u64 64),Z2342,Z2342⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7733 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u31 31),Z4608,(R (R (R u15 Z728 15) u16 16) u31 31),(R (R (R u15 Z728 15) u16 16) u31 31)⟩,⟨(R u65 Z1689 65),(R Z5755 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z7083,Z2610,Z2610⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3759,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1090 22),Z5281,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z1954,(R Z6174 u16 16),Z1954,Z1954⟩,⟨(R u53 Z2810 53),(R Z7440 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,Z4206,Z334,Z334⟩,⟨Z1296,Z5407,Z1296,Z1296⟩,⟨Z2204,(R Z6515 u44 44),Z2204,Z2204⟩,⟨(R u121 Z2944 121),Z7637,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4384 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,Z5551,Z1447,Z1447⟩,⟨Z2382,(R Z6801 u44 44),Z2382,Z2382⟩,⟨Z3207,(R (R Z7782 u31 31) u44 44),Z3207,Z3207⟩⟩,⟨⟨Z888,Z4676,Z888,Z888⟩,⟨(R Z1760 u106 106),(R Z5784 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2668 60),(R Z7190 u16 16),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3803,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1160,Z5309,Z1160,Z1160⟩,⟨(R u103 Z2010 103),(R Z6310 u16 16),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2880 u64 64),(R Z7465 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4256,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1332,Z5445,Z1332,Z1332⟩,⟨Z2226,Z6562,Z2226,Z2226⟩,⟨(R (R Z2998 u106 106) u124 124),Z7669,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z645,Z4482,Z645,Z645⟩,⟨Z1499,Z5579,Z1499,Z1499⟩,⟨(R u103 Z2438 103),(R (R Z6877 u44 44) u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3259,(R (R Z7826 u44 44) u64 64),Z3259,Z3259⟩⟩,⟨⟨Z948,Z4714,Z948,Z948⟩,⟨(R u103 Z1802 103),Z5824,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2715,(R Z7247 u64 64),Z2715,Z2715⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3854,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,Z5334,Z1182,Z1182⟩,⟨(R u48 Z2044 48),Z6370,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2905,Z7502,Z2905,Z2905⟩⟩,⟨⟨Z440,Z4299,Z440,Z440⟩,⟨Z1373,Z5479,Z1373,Z1373⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6650 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u121 Z3040 121),(R Z7696 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4566 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5679,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6983 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3337⟩,⟨⟨(R u4 Z982 4),Z5208,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),Z5865,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),Z7333,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 (R u22 Z1033 22) 53),Z5253,(R u53 (R u22 Z1033 22) 53),(R u53 (R u22 Z1033 22) 53)⟩,⟨Z1933,Z6070,Z1933,Z1933⟩,⟨(R u53 Z2761 53),(R Z7423 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3883,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1254 57),Z5382,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),Z6470,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),(R Z7579 u31 31),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4340,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1406 32),Z5526,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2347,(R Z6764 u16 16),Z2347,Z2347⟩,⟨(R Z3179 u64 64),(R Z7743 u44 44),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4619,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R Z5762 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z7117 u64 64),Z2623,Z2623⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1100 22),Z5287,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1965,(R Z6214 u44 44),Z1965,Z1965⟩,⟨(R u117 Z2833 117),(R Z7445 u16 16),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4220,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1303,Z5414,Z1303,Z1303⟩,⟨(R Z2213 u44 44),(R Z6530 u64 64),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7642 u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z599,Z4398,Z599,Z599⟩,⟨(R Z1471 u31 31),Z5557,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6827,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R Z3232 u64 64),(R (R (R Z7790 u31 31) u44 44) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z911 u86 86),Z4688,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1764 u106 106),Z5791,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u60 Z2677 60),(R Z7194 u16 16),(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3826,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1165,(R Z5317 u106 106),Z1165,Z1165⟩,⟨(R u103 Z2014 103),(R Z6326 u16 16),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R Z2885 u64 64),(R Z7475 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4268,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,Z5450,Z1337,Z1337⟩,⟨Z2233,(R Z6594 u31 31),Z2233,Z2233⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7679 u44 44),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u78 Z681 78),Z4496,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1504 32),Z5586,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6917 u16 16),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3292,(R (R Z7836 u44 44) u64 64),Z3292,Z3292⟩⟩,⟨⟨Z958,Z4718,Z958,Z958⟩,⟨Z1815,Z5830,Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z7279,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3861,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z5339,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨(R u103 Z2057 103),Z6394,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2909,Z7510,Z2909,Z2909⟩⟩,⟨⟨(R Z462 u14 14),Z4309,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1379,Z5484,Z1379,Z1379⟩,⟨Z2316,(R Z6670 u64 64),Z2316,Z2316⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7704 u31 31) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4574 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1597,Z5685,Z1597,Z1597⟩,⟨Z2560,(R (R Z7008 u31 31) u64 64),Z2560,Z2560⟩,Z3352⟩,⟨⟨(R u4 Z989 4),Z5216,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),Z5914,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),Z7343,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R Z5268 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1942,Z6126,Z1942,Z1942⟩,⟨(R u117 Z2781 117),(R (R Z7429 u16 16) u44 44),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z281,Z3907,Z281,Z281⟩,⟨(R u121 Z1271 121),Z5391,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,Z6493,Z2145,Z2145⟩,⟨(R u121 Z2936 121),Z7595,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4362,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1422,Z5531,Z1422,Z1422⟩,⟨(R u48 Z2351 48),(R Z6785 u16 16),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3183,(R Z7758 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z843 65),Z4632,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,(R Z5767 u106 106),Z1720,Z1720⟩,⟨Z2648,(R Z7132 u44 44),Z2648,Z2648⟩,Z3462⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1150 u31 31),Z5298,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1973,Z6253,Z1973,Z1973⟩,⟨(R u117 Z2843 117),(R Z7450 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4236,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1313,Z5422,Z1313,Z1313⟩,⟨Z2217,Z6538,Z2217,Z2217⟩,⟨(R u57 Z2952 57),(R Z7647 u44 44),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z619,Z4414,Z619,Z619⟩,⟨Z1476,Z5562,Z1476,Z1476⟩,⟨(R u48 (R u15 Z2405 15) 48),(R Z6843 u44 44),(R u48 (R u15 Z2405 15) 48),(R u48 (R u15 Z2405 15) 48)⟩,⟨(R Z3237 u31 31),(R Z7803 u44 44),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R Z916 u86 86),Z4694,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1787 u39 39),Z5805,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2695,(R (R Z7201 u16 16) u64 64),Z2695,Z2695⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3830,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1172,Z5322,Z1172,Z1172⟩,⟨(R u103 Z2024 103),(R Z6342 u16 16),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2896,(R (R Z7480 u16 16) u44 44),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z421 65),Z4282,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R Z5467 u106 106),Z1341,Z1341⟩,⟨Z2238,(R Z6610 u44 44),Z2238,Z2238⟩,⟨(R u57 Z3012 57),(R Z7684 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4508,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 (R u22 Z1511 22) 32),(R Z5667 u106 106),(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R Z6937 u16 16) u31 31),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7844 u44 44),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z967,Z4732,Z967,Z967⟩,⟨(R u4 Z1828 4),Z5837,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R Z7296 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3866,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1218,Z5357,Z1218,Z1218⟩,⟨(R u103 Z2066 103),Z6407,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2916 57),Z7518,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4314,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1386,Z5495,Z1386,Z1386⟩,⟨Z2321,(R Z6682 u44 44),Z2321,Z2321⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7722 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4585 u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5696,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2585,(R Z7033 u64 64),Z2585,Z2585⟩,Z3372⟩,⟨⟨(R u68 Z1004 68),Z5223,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1891 53),Z5986,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2749 117),(R Z7389 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),Z5230,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6010 u44 44),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2754 53),(R Z7401 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1233 u96 96),(R Z5373 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2086 57),(R Z6430 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2922 57),(R (R Z7538 u31 31) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4332 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1391,Z5502,Z1391,Z1391⟩,⟨Z2334,Z6694,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7728,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4600,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z5704,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩,⟨Z2607,(R Z7072 u16 16),Z2607,Z2607⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3741,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u22 Z1078 22),(R Z5276 u106 106),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1950,Z6154,Z1950,Z1950⟩,⟨Z2806,(R (R Z7435 u16 16) u31 31),Z2806,Z2806⟩⟩,⟨⟨(R u103 Z317 103),Z4196,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1280 121),Z5403,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2161,Z6510,Z2161,Z2161⟩,⟨(R u121 Z2941 121),Z7633,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4374,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1444 u124 124),(R Z5547 u106 106),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u48 Z2360 48),(R (R Z6792 u16 16) u64 64),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3200,(R Z7765 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z859,Z4646,Z859,Z859⟩,⟨Z1736,(R Z5779 u106 106),Z1736,Z1736⟩,⟨Z2665,(R (R Z7166 u44 44) u64 64),Z2665,Z2665⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1156,Z5305,Z1156,Z1156⟩,⟨(R u103 Z2005 103),(R Z6302 u16 16),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7462 u16 16),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4250,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,Z5429,Z1328,Z1328⟩,⟨Z2223,(R Z6550 u44 44),Z2223,Z2223⟩,⟨(R u121 Z2977 121),(R (R Z7655 u31 31) u44 44),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4476 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1496,Z5575,Z1496,Z1496⟩,⟨(R u15 Z2414 15),(R Z6873 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3247,(R (R Z7811 u44 44) u64 64),Z3247,Z3247⟩⟩,⟨⟨Z940,Z4707,Z940,Z940⟩,⟨(R u103 Z1792 103),Z5813,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2705,Z7234,Z2705,Z2705⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3837,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1179,(R Z5330 u106 106),Z1179,Z1179⟩,⟨(R u103 Z2029 103),Z6358,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2902,(R (R Z7487 u16 16) u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z430 65),Z4296,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1368,Z5475,Z1368,Z1368⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6634 u44 44),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 Z3037 121),(R Z7692 u44 44),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4554 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1533,Z5675,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6945 u16 16) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3321,(R Z7851 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z976 4),Z5200,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z5859,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),(R Z7304 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z5248 u106 106),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u117 Z1917 117),(R Z6042 u16 16),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),(R (R Z7414 u16 16) u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,Z3880,Z225,Z225⟩,⟨(R u57 Z1242 57),(R Z5378 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6454,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z7567,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4337,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1395 32),(R Z5522 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2344,(R Z6710 u64 64),Z2344,Z2344⟩,⟨Z3158,(R (R Z7736 u31 31) u44 44),Z3158,Z3158⟩⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u31 31),Z4614,(R (R (R u15 Z729 15) u16 16) u31 31),(R (R (R u15 Z729 15) u16 16) u31 31)⟩,⟨(R u65 Z1692 65),(R Z5757 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z7084,Z2611,Z2611⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3760,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1093 22),Z5283,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1961,Z6193,Z1961,Z1961⟩,⟨(R u53 Z2817 53),(R Z7441 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4214 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1299,Z5408,Z1299,Z1299⟩,⟨Z2207,Z6517,Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R Z7638 u44 44),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4386,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1453,Z5553,Z1453,Z1453⟩,⟨(R u78 Z2383 78),Z6803,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3208,(R (R Z7787 u31 31) u44 44),Z3208,Z3208⟩⟩,⟨⟨Z892,Z4678,Z892,Z892⟩,⟨Z1761,(R Z5785 u106 106),Z1761,Z1761⟩,⟨(R u60 Z2671 60),(R Z7191 u16 16),(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3806,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,Z5312,Z1161,Z1161⟩,⟨(R u103 Z2011 103),(R (R Z6314 u16 16) u31 31),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2881 u64 64),(R (R Z7467 u16 16) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z384,Z4258,Z384,Z384⟩,⟨Z1333,Z5446,Z1333,Z1333⟩,⟨Z2228,(R Z6566 u64 64),Z2228,Z2228⟩,⟨Z2999,Z7674,Z2999,Z2999⟩⟩,⟨⟨(R Z651 u79 79),Z4484,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1500,Z5580,Z1500,Z1500⟩,⟨Z2439,(R Z6880 u64 64),Z2439,Z2439⟩,⟨Z3260,(R Z7833 u44 44),Z3260,Z3260⟩⟩,⟨⟨Z952,Z4715,Z952,Z952⟩,⟨(R u103 Z1803 103),Z5826,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2716 u124 124),(R Z7256 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3858,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z5335,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R u48 Z2045 48),Z6378,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2906,(R Z7507 u44 44),Z2906,Z2906⟩⟩,⟨⟨Z450,Z4300,Z450,Z450⟩,⟨Z1374,Z5480,Z1374,Z1374⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6654 u44 44),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u121 Z3041 121),(R (R Z7700 u31 31) u44 44),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4568 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1590,Z5681,Z1590,Z1590⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3339⟩,⟨⟨(R u4 Z984 4),(R Z5212 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z5868,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),(R Z7334 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),Z5254,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1935,(R Z6082 u44 44),Z1935,Z1935⟩,⟨(R u53 (R u22 Z2762 22) 53),(R Z7424 u16 16),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3884,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1265 121),Z5386,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2131 u106 106),Z6478,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2933 121),Z7581,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4346,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5527,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2348,(R Z6781 u16 16),Z2348,Z2348⟩,⟨(R Z3180 u64 64),Z7744,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4620,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1706,(R Z5763 u106 106),Z1706,Z1706⟩,⟨Z2634,Z7118,Z2634,Z2634⟩,Z3427⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨(R u22 Z1101 22),Z5288,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1966,(R Z6230 u64 64),Z1966,Z1966⟩,⟨(R u117 Z2834 117),(R Z7447 u16 16),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4224,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,Z5417,Z1305,Z1305⟩,⟨(R Z2214 u44 44),(R Z6533 u31 31),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7643 u31 31),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u15 Z612 15),Z4404,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1472,Z5558,Z1472,Z1472⟩,⟨Z2401,(R Z6828 u64 64),Z2401,Z2401⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7793 u31 31) u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z913 u86 86),Z4690,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1765,Z5792,Z1765,Z1765⟩,⟨(R u60 Z2680 60),(R (R Z7197 u16 16) u44 44),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3827,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1166,Z5318,Z1166,Z1166⟩,⟨(R u103 Z2018 103),(R (R Z6330 u16 16) u44 44),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2891,(R Z7476 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z398 1),(R Z4274 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,Z5452,Z1338,Z1338⟩,⟨Z2235,(R (R Z6598 u31 31) u64 64),Z2235,Z2235⟩,⟨(R u60 (R u57 Z3003 57) 60),(R (R Z7681 u44 44) u64 64),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u78 Z682 78),Z4498,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u22 Z1505 22),(R Z5663 u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u48 Z2456 48),(R Z6934 u16 16),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7838,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z961,Z4719,Z961,Z961⟩,⟨Z1818,Z5831,Z1818,Z1818⟩,⟨(R u53 Z2724 53),(R Z7284 u44 44),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3862,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R Z5353 u106 106),(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨(R u103 Z2059 103),(R Z6398 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2910,(R Z7511 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R Z465 u14 14),Z4310,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1381,Z5486,Z1381,Z1381⟩,⟨Z2318,(R Z6674 u44 44),Z2318,Z2318⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7707 u44 44),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4576 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5686,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2576,Z7023,Z2576,Z2576⟩,Z3353⟩,⟨⟨(R u4 Z990 4),Z5217,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),(R Z5970 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),(R Z7361 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R Z5269 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1944,Z6129,Z1944,Z1944⟩,⟨(R u117 Z2782 117),(R Z7430 u16 16),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3966,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1274 121),Z5392,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2154,Z6494,Z2154,Z2154⟩,⟨(R u121 Z2937 121),(R Z7596 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4364,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1423,(R Z5542 u106 106),Z1423,Z1423⟩,⟨Z2353,(R Z6787 u16 16),Z2353,Z2353⟩,⟨Z3196,(R Z7759 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z845 65),Z4634,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R Z5774 u106 106),Z1726,Z1726⟩,⟨Z2649,(R Z7136 u64 64),Z2649,Z2649⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1151 u31 31),Z5299,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1974,Z6262,Z1974,Z1974⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7452 u16 16) u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4238,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1314,Z5423,Z1314,Z1314⟩,⟨Z2219,Z6541,Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z7648,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4416,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1484,Z5564,Z1484,Z1484⟩,⟨(R u48 Z2407 48),Z6845,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3243,(R Z7807 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z917,Z4696,Z917,Z917⟩,⟨(R Z1788 u39 39),Z5806,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2696,Z7216,Z2696,Z2696⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3831,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1174,Z5323,Z1174,Z1174⟩,⟨(R u103 Z2025 103),(R (R Z6346 u16 16) u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2897,(R (R Z7481 u16 16) u44 44),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z422 65),Z4283,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,(R Z5469 u106 106),Z1349,Z1349⟩,⟨Z2239,Z6614,Z2239,Z2239⟩,⟨(R u57 Z3013 57),(R Z7686 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4509,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1513 32),(R Z5668 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R u48 (R (R Z2479 u16 16) u44 44) 48) u64 64),(R Z6938 u16 16),(R (R u48 (R (R Z2479 u16 16) u44 44) 48) u64 64),(R (R u48 (R (R Z2479 u16 16) u44 44) 48) u64 64)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R Z7845 u44 44) u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z968,Z5193,Z968,Z968⟩,⟨(R u4 Z1831 4),Z5853,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R (R Z7298 u16 16) u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3868,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5358,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2068,Z6409,Z2068,Z2068⟩,⟨(R u57 Z2917 57),(R Z7521 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4316,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1387,Z5497,Z1387,Z1387⟩,⟨Z2322,(R (R Z6685 u44 44) u64 64),Z2322,Z2322⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7723 u44 44),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4586 u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5697,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2600,(R Z7038 u16 16),Z2600,Z2600⟩,Z3373⟩,⟨⟨(R u68 Z1006 68),(R Z5225 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5989,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2750 117),(R (R Z7391 u44 44) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),Z5231,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6014,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2755 53),(R (R Z7406 u16 16) u44 44),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5374 u106 106),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u57 Z2089 57),Z6442,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2926 57),(R Z7559 u44 44),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z517,Z4334,Z517,Z517⟩,⟨Z1392,Z5504,Z1392,Z1392⟩,⟨Z2336,(R Z6697 u64 64),Z2336,Z2336⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7729 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4602,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z5707,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩,⟨Z2608,(R (R Z7077 u16 16) u44 44),Z2608,Z2608⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3756,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u22 Z1087 22),Z5277,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1951,Z6162,Z1951,Z1951⟩,⟨(R u53 Z2807 53),(R Z7438 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u103 Z323 103),Z4198,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1288,Z5404,Z1288,Z1288⟩,⟨(R Z2162 u44 44),(R Z6513 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z2942 121),(R Z7634 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4376,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5549 u106 106),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u48 Z2362 48),Z6794,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3205,(R Z7767 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z864,Z4648,Z864,Z864⟩,⟨Z1741,(R Z5781 u106 106),Z1741,Z1741⟩,⟨Z2666,(R Z7173 u16 16),Z2666,Z2666⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3789,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1157,Z5306,Z1157,Z1157⟩,⟨(R u103 Z2007 103),(R Z6306 u16 16),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2859,(R (R Z7463 u16 16) u44 44),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z377 68),Z4252,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1329,Z5430,Z1329,Z1329⟩,⟨Z2224,Z6553,Z2224,Z2224⟩,⟨(R u121 Z2979 121),(R Z7656 u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4478,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1497,Z5576,Z1497,Z1497⟩,⟨(R u15 Z2417 15),(R Z6874 u44 44),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3256,(R Z7814 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z941,Z4708,Z941,Z941⟩,⟨(R u103 Z1796 103),Z5816,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2713 u124 124),Z7238,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3840,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1180,Z5331,Z1180,Z1180⟩,⟨Z2030,Z6361,Z2030,Z2030⟩,⟨Z2903,(R (R Z7488 u16 16) u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z431 65),Z4297,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,Z5476,Z1370,Z1370⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6638,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R u121 Z3038 121),Z7693,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4556 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1536 78),Z5676,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6972,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3331⟩,⟨⟨(R u4 Z978 4),Z5204,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z5862,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R (R Z7306 u16 16) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 (R u22 Z1030 22) 53),Z5249,(R u53 (R u22 Z1030 22) 53),(R u53 (R u22 Z1030 22) 53)⟩,⟨Z1924,Z6061,Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R (R Z7418 u16 16) u44 44),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,Z3881,Z228,Z228⟩,⟨(R u57 Z1248 57),(R Z5380 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),(R Z6458 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z7576,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4338,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u60 Z1398 60),Z5523,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2345,(R Z6733 u16 16),Z2345,Z2345⟩,⟨Z3175,(R Z7738 u31 31),Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4616,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u65 Z1694 65),(R Z5759 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7107,Z2613,Z2613⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3761,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1098 22),Z5284,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1962,Z6194,Z1962,Z1962⟩,⟨(R u53 Z2819 53),(R (R Z7443 u16 16) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4216 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1300,Z5411,Z1300,Z1300⟩,⟨(R Z2210 u44 44),Z6526,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2946,Z7639,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),Z4390,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1469 u31 31),Z5554,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u78 Z2384 78),(R Z6824 u44 44),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3209,(R (R Z7788 u31 31) u44 44),Z3209,Z3209⟩⟩,⟨⟨Z899,Z4680,Z899,Z899⟩,⟨(R Z1762 u106 106),(R Z5788 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 Z2674 60),(R Z7192 u16 16),(R u60 Z2674 60),(R u60 Z2674 60)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3808,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1163,Z5313,Z1163,Z1163⟩,⟨(R u103 Z2012 103),(R Z6318 u16 16),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2883 u64 64),(R (R Z7469 u16 16) u44 44),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z387,Z4260,Z387,Z387⟩,⟨Z1335,Z5448,Z1335,Z1335⟩,⟨Z2230,(R Z6568 u64 64),Z2230,Z2230⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7677 u64 64),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u78 Z679 78),Z4490,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1501 32),Z5582,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u103 Z2441 103),(R Z6886 u16 16),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3261,(R Z7834 u44 44),Z3261,Z3261⟩⟩,⟨⟨Z954,Z4716,Z954,Z954⟩,⟨Z1805,Z5827,Z1805,Z1805⟩,⟨(R Z2717 u124 124),(R (R Z7260 u31 31) u44 44),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3859,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u22 Z1186 22),Z5336,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u48 Z2050 48),(R Z6382 u44 44),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2907,Z7508,Z2907,Z2907⟩⟩,⟨⟨Z456,Z4306,Z456,Z456⟩,⟨Z1375,Z5482,Z1375,Z1375⟩,⟨Z2295,Z6658,Z2295,Z2295⟩,⟨(R Z3050 u124 124),(R Z7701 u31 31),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4570 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1592,Z5682,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7000 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3341⟩,⟨⟨(R u4 Z986 4),Z5213,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z5871,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),Z7340,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),Z5256,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,(R Z6110 u16 16),Z1937,Z1937⟩,⟨(R u53 (R u22 Z2763 22) 53),(R (R Z7425 u16 16) u31 31),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3885,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1268 121),Z5388,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2141,Z6486,Z2141,Z2141⟩,⟨(R u121 Z2934 121),(R Z7583 u44 44),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,Z4350,Z546,Z546⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5528,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u48 Z2349 48),(R Z6783 u16 16),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3181 u64 64),(R Z7747 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z833,Z4626,Z833,Z833⟩,⟨Z1712,(R Z5764 u106 106),Z1712,Z1712⟩,⟨Z2635,(R Z7123 u44 44),Z2635,Z2635⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,Z5290,Z1129,Z1129⟩,⟨Z1971,(R Z6234 u16 16),Z1971,Z1971⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7448 u16 16) u44 44),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4230,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1310,Z5419,Z1310,Z1310⟩,⟨Z2215,(R Z6534 u31 31),Z2215,Z2215⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7644,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u15 Z615 15),Z4406,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1473 u31 31),Z5560,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u48 Z2402 48),Z6831,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7795 u31 31) u64 64),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z914,Z4691,Z914,Z914⟩,⟨Z1773,Z5794,Z1773,Z1773⟩,⟨(R u60 Z2681 60),(R Z7198 u16 16),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3828,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1167,Z5319,Z1167,Z1167⟩,⟨(R u103 Z2021 103),(R Z6334 u16 16),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2893,(R (R Z7478 u16 16) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z415 65),(R Z4276 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,Z5453,Z1339,Z1339⟩,⟨Z2236,Z6602,Z2236,Z2236⟩,⟨(R u57 Z3010 57),Z7682,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4500,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1507,(R Z5664 u106 106),Z1507,Z1507⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),(R Z6935 u16 16),(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7839 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z964,Z4720,Z964,Z964⟩,⟨(R u4 Z1822 4),Z5833,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),(R (R Z7286 u44 44) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3863,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z5354,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨(R u103 Z2060 103),Z6402,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2911,Z7512,Z2911,Z2911⟩⟩,⟨⟨(R Z466 u14 14),Z4311,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1384,Z5487,Z1384,Z1384⟩,⟨Z2319,(R Z6678 u44 44),Z2319,Z2319⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7711 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4582 u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1601 u96 96),Z5693,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2581,(R Z7028 u44 44),Z2581,Z2581⟩,Z3355⟩,⟨⟨(R u68 Z999 68),Z5218,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨(R u117 Z2747 117),(R (R Z7365 u31 31) u44 44),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R Z5271 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1945,Z6130,Z1945,Z1945⟩,⟨(R u117 Z2784 117),(R Z7431 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z295 15),Z4190,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u121 Z1276 121),Z5393,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2157 u44 44),Z6495,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z2938 121),(R Z7611 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4366,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1441 u96 96),(R Z5543 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2354,(R (R Z6788 u16 16) u44 44),Z2354,Z2354⟩,⟨Z3197,(R Z7760 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z849 65),Z4636,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R Z5775 u106 106),Z1729,Z1729⟩,⟨Z2660,(R (R Z7144 u31 31) u64 64),Z2660,Z2660⟩,Z3467⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1153 u31 31),Z5301,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1975,Z6286,Z1975,Z1975⟩,⟨(R u117 Z2845 117),(R (R (R Z7456 u16 16) u31 31) u44 44),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4240,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1316,Z5425,Z1316,Z1316⟩,⟨Z2220,Z6545,Z2220,Z2220⟩,⟨(R u57 Z2954 57),Z7649,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4418,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1485,Z5565,Z1485,Z1485⟩,⟨(R u48 (R u15 Z2408 15) 48),Z6846,(R u48 (R u15 Z2408 15) 48),(R u48 (R u15 Z2408 15) 48)⟩,⟨Z3244,(R Z7808 u44 44),Z3244,Z3244⟩⟩,⟨⟨Z924,Z4702,Z924,Z924⟩,⟨Z1789,Z5809,Z1789,Z1789⟩,⟨Z2698,(R Z7226 u64 64),Z2698,Z2698⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3832,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1176,Z5325,Z1176,Z1176⟩,⟨(R u103 Z2026 103),(R (R Z6348 u16 16) u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2899,(R (R (R Z7482 u16 16) u44 44) u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z424 65),Z4284,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u31 31),(R Z5471 u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2240,Z6618,Z2240,Z2240⟩,⟨(R u57 Z3014 57),(R Z7687 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4510,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 (R u22 Z1515 22) 32),(R Z5670 u106 106),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R (R u48 (R (R Z2480 u16 16) u44 44) 48) u64 64),(R (R Z6941 u16 16) u44 44),(R (R u48 (R (R Z2480 u16 16) u44 44) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u44 44) 48) u64 64)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7847 u44 44) u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z969,Z5194,Z969,Z969⟩,⟨(R u4 Z1834 4),Z5855,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),(R Z7299 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3873,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1230 u86 86) u96 96),Z5359,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2072,Z6410,Z2072,Z2072⟩,⟨(R u57 Z2918 57),(R Z7526 u44 44),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,Z4322,Z493,Z493⟩,⟨Z1388,Z5498,Z1388,Z1388⟩,⟨Z2325,(R (R Z6686 u44 44) u64 64),Z2325,Z2325⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7724 u44 44),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4587 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1617 32),Z5698,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2601,(R Z7053 u16 16),Z2601,Z2601⟩,Z3375⟩,⟨⟨(R u68 Z1008 68),Z5226,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),Z5990,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z7394 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),Z5233,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6022,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2756 53),(R (R Z7410 u16 16) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3878,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,(R Z5376 u106 106),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z6446 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),(R (R Z7560 u44 44) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z529,Z4335,Z529,Z529⟩,⟨Z1393,Z5505,Z1393,Z1393⟩,⟨Z2339,(R Z6698 u64 64),Z2339,Z2339⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7732 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R u15 Z726 15) u16 16) u31 31),Z4604,(R (R (R u15 Z726 15) u16 16) u31 31),(R (R (R u15 Z726 15) u16 16) u31 31)⟩,⟨(R u1 Z1663 1),(R Z5753 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,(R (R Z7081 u16 16) u64 64),Z2609,Z2609⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3758,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u22 Z1088 22),Z5279,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1952,(R Z6166 u64 64),Z1952,Z1952⟩,⟨(R u53 Z2808 53),(R (R Z7439 u16 16) u44 44),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4200,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1291,Z5406,Z1291,Z1291⟩,⟨Z2189,(R Z6514 u44 44),Z2189,Z2189⟩,⟨(R u121 Z2943 121),Z7635,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4382 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5550 u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2365,Z6795,Z2365,Z2365⟩,⟨Z3206,(R Z7768 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u22 Z882 22),Z4674,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1744,(R Z5782 u106 106),Z1744,Z1744⟩,⟨Z2667,(R Z7189 u16 16),Z2667,Z2667⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3801,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1158,Z5308,Z1158,Z1158⟩,⟨(R u103 Z2008 103),(R Z6309 u16 16),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2878,(R Z7464 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z378 68),Z4254,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1331,(R Z5444 u106 106),Z1331,Z1331⟩,⟨Z2225,Z6561,Z2225,Z2225⟩,⟨(R u121 Z2981 121),(R Z7658 u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z644,Z4480,Z644,Z644⟩,⟨Z1498,Z5577,Z1498,Z1498⟩,⟨(R u15 Z2420 15),(R Z6876 u44 44),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3258,Z7819,Z3258,Z3258⟩⟩,⟨⟨Z942,Z4713,Z942,Z942⟩,⟨(R u103 Z1797 103),Z5823,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2714 u124 124),(R Z7239 u31 31),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3841,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1181,Z5332,Z1181,Z1181⟩,⟨(R u48 Z2041 48),Z6362,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2904,Z7501,Z2904,Z2904⟩⟩,⟨⟨Z436,Z4298,Z436,Z436⟩,⟨Z1372,Z5477,Z1372,Z1372⟩,⟨(R (R Z2292 u106 106) u124 124),Z6646,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z3039 121),Z7694,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4560 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1545 78),Z5678,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6973 u31 31),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3335⟩,⟨⟨(R u4 Z980 4),Z5207,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z5864,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),Z7332,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z5250,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z1928,(R Z6066 u31 31),Z1928,Z1928⟩,⟨(R u53 (R u22 Z2760 22) 53),(R (R Z7422 u16 16) u64 64),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨(R u22 Z238 22),Z3882,(R u22 Z238 22),(R u22 Z238 22)⟩,⟨(R u57 Z1253 57),(R Z5381 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2126 121),Z6462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),(R Z7577 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z543,Z4339,Z543,Z543⟩,⟨(R u60 (R u32 Z1401 32) 60),Z5524,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2346,(R Z6749 u16 16),Z2346,Z2346⟩,⟨Z3177,(R (R Z7740 u31 31) u64 64),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z814 1),Z4618,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5760 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2622,Z7108,Z2622,Z2622⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3762,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1099 22),Z5286,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1963,Z6202,Z1963,Z1963⟩,⟨(R u53 Z2821 53),(R (R Z7444 u16 16) u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4218,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,Z5413,Z1302,Z1302⟩,⟨(R Z2212 u44 44),(R Z6529 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 (R u57 Z2947 57) 60),Z7640,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u68 Z592 68),Z4392,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1470 u31 31),Z5555,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u78 Z2394 78),Z6826,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3211,(R (R Z7789 u31 31) u44 44),Z3211,Z3211⟩⟩,⟨⟨Z905,Z4686,Z905,Z905⟩,⟨(R Z1763 u106 106),Z5790,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u60 Z2675 60),(R (R Z7193 u16 16) u31 31),(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3528⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3823,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1164,Z5315,Z1164,Z1164⟩,⟨(R u103 Z2013 103),(R Z6322 u16 16),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2884 u64 64),(R (R Z7474 u16 16) u44 44),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4266,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,Z5449,Z1336,Z1336⟩,⟨Z2232,(R Z6570 u31 31),Z2232,Z2232⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7678 u44 44),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u78 Z680 78),Z4494,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 (R u22 Z1502 22) 32),Z5583,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u103 Z2444 103),(R Z6902 u16 16),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3263,(R Z7835 u44 44),Z3263,Z3263⟩⟩,⟨⟨Z956,Z4717,Z956,Z956⟩,⟨(R u103 Z1808 103),Z5828,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2718 u124 124),(R (R Z7264 u31 31) u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3860,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1191 32),Z5338,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2053 u39 39),Z6386,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2908,Z7509,Z2908,Z2908⟩⟩,⟨⟨(R Z461 u14 14),Z4308,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1377,Z5483,Z1377,Z1377⟩,⟨Z2299,Z6666,Z2299,Z2299⟩,⟨(R u60 Z3061 60),(R Z7703 u31 31),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4572 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1594,Z5683,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7004 u31 31) u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3351⟩,⟨⟨(R u4 Z987 4),Z5214,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),(R Z5895 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),(R Z7342 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),Z5257,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1939,Z6114,Z1939,Z1939⟩,⟨(R u117 Z2780 117),(R Z7428 u16 16),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3886,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1270 121),Z5389,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2143,(R Z6490 u64 64),Z2143,Z2143⟩,⟨(R u121 Z2935 121),(R Z7587 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4354,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5530,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u48 Z2350 48),(R (R Z6784 u16 16) u31 31),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3182 u64 64),(R Z7753 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4628,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1718,(R Z5766 u106 106),Z1718,Z1718⟩,⟨Z2647,(R Z7127 u64 64),Z2647,Z2647⟩,Z3460⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,Z5291,Z1135,Z1135⟩,⟨Z1972,Z6238,Z1972,Z1972⟩,⟨(R u117 Z2836 117),(R Z7449 u16 16),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4234,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1311,(R Z5421 u106 106),Z1311,Z1311⟩,⟨Z2216,Z6537,Z2216,Z2216⟩,⟨(R u57 Z2951 57),Z7646,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z618,Z4408,Z618,Z618⟩,⟨Z1475,Z5561,Z1475,Z1475⟩,⟨(R u48 Z2404 48),Z6842,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7802 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R Z915 u86 86),Z4692,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1779,Z5795,Z1779,Z1779⟩,⟨Z2693,(R Z7199 u16 16),Z2693,Z2693⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3829,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1169,Z5321,Z1169,Z1169⟩,⟨(R u103 Z2023 103),(R Z6338 u16 16),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2895,(R (R Z7479 u16 16) u44 44),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z418 65),Z4281,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,(R Z5465 u106 106),Z1340,Z1340⟩,⟨Z2237,Z6606,Z2237,Z2237⟩,⟨(R u57 Z3011 57),Z7683,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4506,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u22 Z1509 22),(R Z5666 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R u48 (R (R Z2477 u16 16) u44 44) 48) u64 64),(R Z6936 u16 16),(R (R u48 (R (R Z2477 u16 16) u44 44) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u44 44) 48) u64 64)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7843 u44 44),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z966,Z4730,Z966,Z966⟩,⟨(R u4 Z1825 4),Z5834,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),(R Z7289 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3864,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1215,Z5355,Z1215,Z1215⟩,⟨(R u103 Z2062 103),Z6406,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2914 57),Z7514,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4312,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1385,Z5494,Z1385,Z1385⟩,⟨Z2320,(R Z6680 u44 44),Z2320,Z2320⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7720,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4584 u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5694,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2582,(R (R Z7030 u44 44) u64 64),Z2582,Z2582⟩,Z3359⟩,⟨⟨(R u68 Z1002 68),Z5220,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),Z5982,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),(R (R Z7369 u31 31) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R Z5273 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1946,Z6138,Z1946,Z1946⟩,⟨(R u117 Z2785 117),(R (R Z7433 u16 16) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z304 u39 39),Z4192,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1277 121),Z5395,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2159 u44 44),(R Z6498 u31 31),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z2939 121),Z7619,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4367,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5545 u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2356,(R Z6789 u16 16),Z2356,Z2356⟩,⟨Z3198,(R Z7761 u44 44),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z851 65),Z4642,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R Z5777 u106 106),Z1734,Z1734⟩,⟨Z2661,(R Z7164 u44 44),Z2661,Z2661⟩,Z3477⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3783,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1154 u31 31),Z5302,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1976,(R Z6294 u16 16),Z1976,Z1976⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7457 u16 16) u31 31),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4246,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1322,Z5426,Z1322,Z1322⟩,⟨Z2221,Z6546,Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z7650,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4420,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1487,Z5572,Z1487,Z1487⟩,⟨(R u48 (R u15 Z2411 15) 48),(R Z6847 u64 64),(R u48 (R u15 Z2411 15) 48),(R u48 (R u15 Z2411 15) 48)⟩,⟨Z3245,(R Z7809 u44 44),Z3245,Z3245⟩⟩,⟨⟨Z930,Z4704,Z930,Z930⟩,⟨(R Z1790 u39 39),Z5810,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2699,Z7228,Z2699,Z2699⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3833,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1177,Z5326,Z1177,Z1177⟩,⟨(R u103 Z2027 103),Z6350,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2900,(R Z7483 u16 16),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z427 65),Z4290,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u31 31),(R Z5472 u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2241,Z6622,Z2241,Z2241⟩,⟨(R u57 Z3015 57),(R Z7688 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4511,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u22 Z1518 22),(R Z5671 u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2507,(R Z6942 u16 16),Z2507,Z2507⟩,⟨Z3317,(R (R Z7848 u44 44) u64 64),Z3317,Z3317⟩⟩,⟨⟨Z970,Z5196,Z970,Z970⟩,⟨(R u4 Z1837 4),Z5856,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),(R (R Z7302 u16 16) u44 44),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3874,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1231 u86 86),Z5361,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2082 u112 112),(R Z6414 u31 31),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2920 57),Z7528,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4324,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1389,Z5499,Z1389,Z1389⟩,⟨Z2328,(R (R Z6687 u44 44) u64 64),Z2328,Z2328⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7726 u44 44) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4588 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5700,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2602,(R Z7068 u16 16),Z2602,Z2602⟩,Z3380⟩,⟨⟨(R u68 Z1010 68),Z5227,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),Z5998,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),(R Z7396 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39817 ok39817)
